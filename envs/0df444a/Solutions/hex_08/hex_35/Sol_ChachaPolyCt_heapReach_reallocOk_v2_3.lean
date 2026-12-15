-- Prove2me | solution 3 for ChachaPolyCt.heapReach_reallocOk_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T02:53:12.787463+00:00
-- url     : https://prove2.me/submissions/8e96986a-1ea6-4c25-8fd9-690bbf6c17f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Theorems.hex_a9.hex_eb.Thm_ChachaPolyCt_minv_init_v4
import Theorems.hex_c7.hex_00.Thm_ChachaPolyCt_minv_frame_v4
import Theorems.hex_69.hex_73.Thm_ChachaPolyCt_minv_mallocOk_v4
import Theorems.hex_08.hex_ad.Thm_ChachaPolyCt_minv_callocOk_v4
import Theorems.hex_59.hex_ed.Thm_ChachaPolyCt_minv_realloc_nullOk_v4
import Theorems.hex_67.hex_50.Thm_ChachaPolyCt_minv_reallocOk_v4
import Theorems.hex_10.hex_19.Thm_ChachaPolyCt_minv_free_nullOk_v4
import Theorems.hex_48.hex_78.Thm_ChachaPolyCt_minv_freeOk_v4

section
section
/-! q812 level-0 reduction: the reachable states `HeapReach_v2` satisfy `MInv_v2`, so `MInv_v2`'s call
contracts transfer to `HeapReach_v2`. -/

open ChachaPolyCt Arm64

namespace Q812R2

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem entry_of_lowEq {entry : BitVec 64} {S : Secrets} {s₁ s₂ : State} (hl : LowEq S s₁ s₂)
    (hpc : s₁.pc = entry) (hst : s₁.status = .Running) (hL : ImageLoaded s₂)
    (hc : ¬ CallStop s₂ s₂) (hE : EnvOk s₂ ∧ s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧
      s₂.regs.read 30 ∈ returnSites entry) : HeapEntry entry s₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, hpc', -, -, -, -, hst', -⟩ := hl
  exact ⟨hpc' ▸ hpc, hst' ▸ hst, hL, hc, hE⟩

/-- Transfer a call contract to a stronger precondition and a postcondition implied at the
return. -/
theorem ctCall_mono {prog : Program} {entry : BitVec 64} {P : Type}
    {Pre Pre2 : P → State → Prop} {secIn : P → Secrets} {secOut : P → State → State → Secrets}
    {Post Post2 : P → State → State → Prop}
    (hpre : ∀ p s, HeapEntry entry s → Pre2 p s → Pre p s)
    (hpost : ∀ p s₀ s, HeapEntry entry s₀ → Pre2 p s₀ → HeapReturn prog s₀ s → Post p s₀ s →
      Post2 p s₀ s)
    (h : CtCall prog entry Pre secIn secOut Post) : CtCall prog entry Pre2 secIn secOut Post2 := by
  unfold CtCall Arm64Ct.CtCall Arm64Ct.CtCallOut Arm64Ct.CtRun at *
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro p s₁ s₂ hpc hst hL1 hL2 hc1 hc2 hP1 hP2 hlow
    have he1 : HeapEntry entry s₁ := ⟨hpc, hst, hL1, hc1, hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1⟩
    have he2 : HeapEntry entry s₂ := entry_of_lowEq hlow hpc hst hL2 hc2
      ⟨hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2.1⟩
    obtain ⟨hr, hrun⟩ := h1 p s₁ s₂ hpc hst hL1 hL2 hc1 hc2
      ⟨hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1, hpre p s₁ he1 hP1.2.2.2.2⟩
      ⟨hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2.1, hpre p s₂ he2 hP2.2.2.2.2⟩ hlow
    refine ⟨hr, fun s₁' s₂' tr₁ tr₂ hr1 hr2 => ?_⟩
    obtain ⟨hct, hl1, hl2, w, hlw, hp1, hp2⟩ := hrun s₁' s₂' tr₁ tr₂ hr1 hr2
    exact ⟨hct, hl1, hl2, w, hlw,
      ⟨hp1.1, hp1.2.1, hpost p s₁ s₁' he1 hP1.2.2.2.2 ⟨tr₁, hr1⟩ hp1.2.2⟩,
      ⟨hp2.1, hp2.2.1, hpost p s₂ s₂' he2 hP2.2.2.2.2 ⟨tr₂, hr2⟩ hp2.2.2⟩⟩
  · intro p s hpc hst hL hc hP
    have he : HeapEntry entry s := ⟨hpc, hst, hL, hc, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
    exact h2 p s hpc hst hL hc ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hpre p s he hP.2.2.2.2⟩

/-- The postcondition of a call contract at one run, from equal entry states. -/
theorem ctCall_post {prog : Program} {entry : BitVec 64} {P : Type}
    {Pre : P → State → Prop} {secIn : P → Secrets} {secOut : P → State → State → Secrets}
    {Post : P → State → State → Prop}
    (h : CtCall prog entry Pre secIn secOut Post) {p : P} {s₀ s : State}
    (he : HeapEntry entry s₀) (hP : Pre p s₀) (hr : HeapReturn prog s₀ s) : Post p s₀ s := by
  unfold CtCall Arm64Ct.CtCall Arm64Ct.CtCallOut Arm64Ct.CtRun at h
  obtain ⟨hpc, hst, hL, hc, hE, hd, hsp, hret⟩ := he
  obtain ⟨tr, hrun⟩ := hr
  obtain ⟨-, hrun'⟩ := h.1 p s₀ s₀ hpc hst hL hL hc hc ⟨hE, hd, hsp, hret, hP⟩ ⟨hE, hd, hsp, hret, hP⟩
    (lowEq_refl _ _)
  obtain ⟨-, -, -, _, -, hp, -⟩ := hrun' s s tr tr hrun hrun
  exact hp.2.2

def pubArgs (p : HeapArgs) : HeapArgs := { p with sec := Secrets.none }

theorem pre_pub {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {env : HeapEnv}
    {p : HeapArgs} {s : State} (hH : H env p.L p.R p.b p.n p.t s) (hs : HeapStackPre env p s) :
    HeapCallPre H env (pubArgs p) s :=
  ⟨hH, fun _ h => h.elim, fun h => h, fun h => h, hs.1, hs.2⟩

theorem stack_of {Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop} {env : HeapEnv}
    {p : HeapArgs} {s : State} (h : HeapCallPre Inv env p s) : HeapStackPre env p s :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

end Q812R2

end
end

section
section


end
end

section
section
/-! q812 level-0 reduction over `MInv_v4`: the reachable states `HeapReach_v2` satisfy `MInv_v4`
(by the eight `minv_*_v4` statements), so `MInv_v4`'s call contracts transfer to `HeapReach_v2`.
`RedT3`'s proof (after `RedT2`) with `MInv_v4` in place of `MInv_v2`. -/

open ChachaPolyCt Arm64

namespace Q812R4

open Q812R2

theorem minv_mono' {env L R b n t b' n' t' s} (h : MInv_v4 env L R b n t s)
    (hb : b' ≤ b) (hn : n' ≤ n) (ht : t' ≤ t) : MInv_v4 env L R b' n' t' s := by
  obtain ⟨st, rs, h1, h2, hx, h3, h4, h5, h6, h7, ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4⟩, h9, h10⟩ := h
  exact ⟨st, rs, h1, h2, hx, h3, h4, h5, h6, h7, ⟨Bh, Nh, Th, I0, T0, ivs, by omega, by omega, by omega, a4⟩,
    h9, h10⟩

theorem minv_live {env L R b n t s} (h : MInv_v4 env L R b n t s) : HeapLive env L s := by
  obtain ⟨_, _, _, _, _, _, _, _, h6, _⟩ := h
  exact h6

theorem reach_minv (k : State → State) (hk : KernelOk k) {env L R b n t s} (h : HeapReach_v2 (kernelProgram k) env L R b n t s) :
    MInv_v4 env L R b n t s := by
  induction h with
  | init h1 h2 h3 h4 h5 => exact minv_init_v4 _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  | frame _ hf ih => exact minv_frame_v4 _ _ _ _ _ _ _ _ ih hf
  | mono _ h1 h2 h3 ih => exact minv_mono' ih h1 h2 h3
  | malloc p _ he hs h0 h1 h2 h3 h4 h5 hr _ ih =>
    exact (ctCall_post (minv_mallocOk_v4 k hk _) (p := pubArgs p) he
      ⟨pre_pub ih hs, h0, h1, h2, h3, h4, h5⟩ hr).2.2
  | calloc p _ he hs h0 h1 h2 h3 h4 h5 h6 h7 h8 hr _ ih =>
    exact (ctCall_post (minv_callocOk_v4 k hk _) (p := pubArgs p) he
      ⟨pre_pub ih hs, h0, fun h => h, h1, h2, h3, h4, h5, h6, h7, h8⟩ hr).2.2.2
  | realloc_null p _ he hs h0 h1 h2 h3 h4 h5 h6 hr _ ih =>
    exact (ctCall_post (minv_realloc_nullOk_v4 k hk _) (p := pubArgs p) he
      ⟨pre_pub ih hs, h0, fun h => h, h1, h2, h3, h4, h5, h6⟩ hr).2.2
  | realloc p e _ he hs hb h0 h1 h2 h3 h4 h5 h6 hr _ ih =>
    obtain ⟨e', hb', -, -, -, hI⟩ := ctCall_post (minv_reallocOk_v4 k hk _) (p := pubArgs p) he
      ⟨pre_pub ih hs, ⟨e, hb, h0, fun _ _ h => h⟩, fun h => h, h1, h2, h3, h4, h5, h6⟩ hr
    have : e' = e := Option.some.inj (hb'.symm.trans hb)
    subst this; exact hI
  | free_null p _ he hs h0 hr _ ih =>
    exact (ctCall_post (minv_free_nullOk_v4 k hk _) (p := pubArgs p) he ⟨pre_pub ih hs, h0⟩ hr).2
  | free p e _ he hs hb h0 hr _ ih =>
    obtain ⟨e', hb', -, hI⟩ := ctCall_post (minv_freeOk_v4 k hk _) (p := pubArgs p) he
      ⟨pre_pub ih hs, ⟨e, hb, h0, fun _ _ h => h⟩⟩ hr
    have : e' = e := Option.some.inj (hb'.symm.trans hb)
    subst this; exact hI

theorem pre_conv (k : State → State) (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs} {s : State}
    (h : HeapCallPre (HeapReach_v2 (kernelProgram k)) env p s) : HeapCallPre MInv_v4 env p s :=
  ⟨reach_minv k hk h.1, h.2⟩

theorem reallocOk_v2 (k : State → State) (hk : KernelOk k) : HeapReallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := fun env =>
  ctCall_mono (fun _ _ _ hP => ⟨pre_conv k hk hP.1, hP.2⟩)
    (fun p _ _ he hP hr hQ => by
      obtain ⟨hpre, ⟨e, hb, h0, -⟩, -, h1, h2, h3, h4, h5, h6⟩ := hP
      obtain ⟨e', hb', hpost, hf, hcopy, hI⟩ := hQ
      have : e' = e := Option.some.inj (hb'.symm.trans hb)
      subst this
      exact ⟨e', hb', hpost, hf, hcopy,
        HeapReach_v2.realloc p e' hpre.1 he (stack_of hpre) hb h0 h1 h2 h3 h4 h5 h6 hr
          (minv_live hI)⟩)
    (minv_reallocOk_v4 k hk env)

end Q812R4

theorem ChachaPolyCt.heapReach_reallocOk_v2_dev4 :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) :=
  fun k hk => Q812R4.reallocOk_v2 k hk

end
end

section
section
/-! The five reductions over `MInv_v4` under the development names `build_solution` looks for. -/

open ChachaPolyCt

theorem Q812R4.heapReach_reallocOk_v2_dev :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) :=
  ChachaPolyCt.heapReach_reallocOk_v2_dev4

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  apply Q812R4.heapReach_reallocOk_v2_dev <;> assumption

end
