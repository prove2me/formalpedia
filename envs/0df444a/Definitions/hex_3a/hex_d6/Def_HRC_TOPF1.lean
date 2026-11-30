-- Prove2me | Definitions.hex_3a.hex_d6.Def_HRC_TOPF1
-- name    : HRC_TOPF1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:56:04.433645+00:00
-- url     : https://prove2.me/theorems/3ad64198-f256-580e-af0e-30687adb3f2c
-- title:
--   Hypergraph recovery library, part TOPF1 (TOPF)
-- statement:
--   Part `HRC_TOPF1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.TOPF.Main`: TOPF / Main — `theorem_1_1` from the certificates of the PATCHED machine functions
--
--   It builds on the parts `HRC_IMPL4`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_32.hex_cb.Def_HRC_IMPL4

section
open PunctSketch
namespace HypRecov.TOPF
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed ComputableInO)
open HypRecov.TOP HypRecov.IMPL.TOPC HypRecov.LS
def updModsGF (Co : CoreSk) (C c : ℕ) (pre : List Bool) : List ℕ :=
  if phiRaw C c pre ≤ pre.length then updModsF Co pre else []
def updHGF (Co : CoreSk) (C c : ℕ) (p : List Bool × List ℕ) : List Bool :=
  if phiRaw C c p.1 ≤ p.1.length then updHRawF Co p else []
theorem LS_updModsGF (Co : CoreSk) (C c : ℕ) (h : CertModsF Co C c) :
    LS (updModsGF Co C c) Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) :=
  LS.congr (LS_guard C c (fun x => x) LS.id (fun _ => le_rfl) (updModsF Co) h [])
    (fun _ => rfl)
theorem LS_updHGF (Co : CoreSk) (C c : ℕ) (h : CertHF Co C c) :
    LS (updHGF Co C c) (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encBits := by
  have hg := LS_guard (encIn := encPair Turing.MultiTapeTM.encBits
    (encList Turing.MultiTapeTM.encNat)) (encOut := Turing.MultiTapeTM.encBits) C c
    (fun p : List Bool × List ℕ => p.1) LS.fst len_fst_le (updHRawF Co) h []
  refine LS.congr hg (fun p => ?_)
  unfold updHGF
  rfl
theorem updModsGF_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    updModsGF Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ) =
      updModsG Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ) := by
  unfold updModsGF updModsG
  rw [updModsF_updPrefix]
theorem updHGF_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) (rs : List ℕ) :
    updHGF Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ, rs) =
      updHG Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ, rs) := by
  unfold updHGF updHG
  rw [updHRawF_updPrefix]
theorem updModsGF_pos (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    ∀ q ∈ updModsGF Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ), 0 < q := by
  rw [updModsGF_updPrefix]
  exact updModsG_pos Co hpos C c n r k m bits y B Δ
theorem theorem_1_1_of_certsF (Co : CoreSk)
    (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (hsize : ∃ C₀ c₀ : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), 2 ≤ r → r ≤ n → 2 ≤ k →
      Co.N n r k + ((Co.md n r k ρ).map fun q => Nat.size q + 1).sum ≤
        C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀)
    (hprob : ∀ n r k : ℕ, 2 ≤ r → r ≤ n → 2 ≤ k → ∀ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = r) → ∀ σ : List (Finset (Fin n) × ℤ), IsValidStream E (qid r k) σ →
        coinProb (fun ω : Fin (Co.N n r k) → Fin 2 =>
          Co.dec n r k (PR.bitsOf ω) (coreVals Co n r k (PR.bitsOf ω) (net σ)) ≠
            FIN.canonOut E k) ≤ 1 / 8)
    (hcerts : ∃ C c : ℕ, CertsF Co C c) :
    ∃ (A : LinearSketch) (C c : ℕ), ∀ (n r k : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 2 ≤ k → 0 < η →
      η < 1 / 4 →
      SketchGuarantee A C c n r k (n * r * k) η (qid r k) (fun E out => IsCorrect E k out) := by
  obtain ⟨Cp, cp, ⟨di, hI⟩, ⟨ds, hS⟩, ⟨dd, hD⟩, hMo, hH⟩ := hcerts
  obtain ⟨C₀, c₀, hsz⟩ := hsize
  obtain ⟨Mi, Ki, hMi⟩ := machine_of_inO hI
  obtain ⟨Ms, Ks, hMs⟩ := machine_of_inO hS
  obtain ⟨Md, Kd, hMd⟩ := machine_of_inO hD
  obtain ⟨Mu, Cu, du, hMu⟩ := LS.streamUpdate (updModsGF Co Cp cp) (LS_updModsGF Co Cp cp hMo)
    (updHGF Co Cp cp) (LS_updHGF Co Cp cp hH)
  have hQ := PLb_Qb C₀ c₀ Cp cp
  obtain ⟨Ct1, ct1, hT1⟩ := PLb_time hQ (Ki * 2 ^ (di + 3)) (di + 1)
  obtain ⟨Ct2, ct2, hT2⟩ := PLb_time hQ (Ks * 2 ^ (ds + 3)) (ds + 1)
  obtain ⟨Ct3, ct3, hT3⟩ := PLb_time hQ (Kd * 2 ^ (dd + 3)) (dd + 1)
  obtain ⟨Ct4, ct4, hT4⟩ := PLb_time hQ (Cu * 2 ^ du) du
  obtain ⟨Cs1, cs1, hS1⟩ := PLb_space hQ (3 * Ki)
  obtain ⟨Cs2, cs2, hS2⟩ := PLb_space hQ (3 * Ks)
  obtain ⟨Cs3, cs3, hS3⟩ := PLb_space hQ (3 * Kd)
  obtain ⟨Cs4, cs4, hS4⟩ := PLb_space hQ Cu
  obtain ⟨Cs5, cs5, hS5⟩ := PLb_space hQ 1
  set CC := Ct1 + Ct2 + Ct3 + Ct4 + Cs1 + Cs2 + Cs3 + Cs4 + Cs5 with hCC
  set cc := ct1 + ct2 + ct3 + ct4 + cs1 + cs2 + cs3 + cs4 + cs5 with hcc
  refine ⟨⟨Mi, Mu, Ms, Md, fun n r k m => nCopies m * Co.N n r k, fun _ _ _ _ => 2⟩, CC, cc, ?_⟩
  intro n r k η hr hrn hk hη hη4
  have hv : Valid n r k := ⟨hr, hrn, hk⟩
  have hw := hv.w_pos
  have hT1 := hT1 n r k η hv hη hη4 0
  have hT2 := hT2 n r k η hv hη hη4 0
  have hT3 := hT3 n r k η hv hη hη4 0
  have hT4 := hT4 n r k η hv hη hη4
  have hS1 := hS1 n r k η hv hη hη4
  have hS2 := hS2 n r k η hv hη hη4
  have hS3 := hS3 n r k η hv hη hη4
  have hS4 := hS4 n r k η hv hη hη4
  have hS5 := hS5 n r k η hv hη hη4
  set m := ⌈1 / η⌉₊ with hm
  set w := n * r * k with hwdef
  have TB : ∀ ℓ Cx cx, Cx ≤ CC → cx ≤ cc → timeBudget Cx cx w η ℓ ≤ timeBudget CC cc w η ℓ :=
    fun ℓ Cx cx h1 h2 => timeBudget_mono hw hη hη4 ℓ h1 h2
  have SB : ∀ Cx cx, Cx ≤ CC → cx ≤ cc → spaceBudget Cx cx w η ≤ spaceBudget CC cc w η :=
    fun Cx cx h1 h2 => spaceBudget_mono hw hη hη4 h1 h2
  set Q := Qb C₀ c₀ Cp cp n r k m with hQdef
  have hWm : ∀ ρ, Co.N n r k + ((Co.md n r k ρ).map fun q => Nat.size q + 1).sum ≤ Wm C₀ c₀ n r k :=
    fun ρ => hsz n r k ρ hr hrn hk
  have hst : ∀ bits y, (skB Co Cp cp n r k m bits y).length ≤ Wst C₀ c₀ Cp cp n r k m :=
    fun bits y => length_skB_le Co hpos Cp cp n r k m bits y _ hWm
  have hNW : Co.N n r k ≤ Wm C₀ c₀ n r k := (Nat.le_add_right _ _).trans (hWm [])
  have hphi : phiP Cp cp n r k m ≤ Q := by simp only [hQdef, Qb]; omega
  have hWQ : Wst C₀ c₀ Cp cp n r k m ≤ Q := by simp only [hQdef, Qb]; omega
  have hdecrun : ∀ (bits : List Bool) (y : Finset (Fin n) → ℤ),
      SpikyCVP.RunsWithin Md (encDec n r k m (skB Co Cp cp n r k m bits y))
          (decT Co (n, r, k, m, skT Co Cp cp n r k m bits y)) (timeBudget CC cc w η 0) ∧
        SpaceWithin Md (encDec n r k m (skB Co Cp cp n r k m bits y)) (spaceBudget CC cc w η) := by
    intro bits y
    have h := hMd (n, r, k, m, skT Co Cp cp n r k m bits y)
    rw [decTF_skT, encDecT_eq, ← skB_eq] at h
    have hin : (encDec n r k m (skB Co Cp cp n r k m bits y)).length ≤ Q := by
      have := hst bits y
      simp only [encDec, List.length_append, HypRecov.encBits, List.length_flatMap]
      have e : (HypRecov.encBits (skB Co Cp cp n r k m bits y)).length =
          2 * (skB Co Cp cp n r k m bits y).length + 1 := Turing.MultiTapeTM.length_frame _
      simp only [HypRecov.encBits, List.length_append, List.length_flatMap] at e
      simp only [hQdef, Qb]
      omega
    refine ⟨LS.runsWithin_mono h.1 ?_, LS.spaceWithin_mono h.2 ?_⟩
    · refine le_trans ?_ (hT3.trans (TB _ _ _ (by omega) (by omega)))
      exact time_arith Kd _ _ Q dd hin hphi
    · refine le_trans ?_ (hS3.trans (SB _ _ (by omega) (by omega)))
      exact space_arith Kd _ _ Q hin hphi
  refine ⟨by norm_num, fun ω y => skB Co Cp cp n r k m (PR.bitsOf ω) y, fun ω => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro y
    dsimp only
    refine le_trans ?_ (hS5.trans (SB _ _ (by omega) (by omega)))
    have := hst (PR.bitsOf ω) y
    omega
  ·
    have h := (hMi (n, r, k, m, coinList ω)).1
    rw [encInitT_eq] at h
    have e : encSt (initT Co Cp cp (n, r, k, m, coinList ω)) =
        skB Co Cp cp n r k m (PR.bitsOf ω) 0 := by rw [initT_eq]; rfl
    rw [e] at h
    refine LS.runsWithin_mono h ?_
    have hin : (encInit n r k m (coinList ω)).length ≤ Q := by
      have := length_encInit_le n r k m (N := nCopies m * Co.N n r k) ω
      have : nCopies m * Co.N n r k ≤ nCopies m * Wm C₀ c₀ n r k := Nat.mul_le_mul_left _ hNW
      simp only [hQdef, Qb]
      omega
    refine le_trans ?_ (hT1.trans (TB _ _ _ (by omega) (by omega)))
    exact time_arith Ki _ _ Q di hin hphi
  ·
    have h := (hMi (n, r, k, m, coinList ω)).2
    rw [encInitT_eq] at h
    refine LS.spaceWithin_mono h ?_
    have hin : (encInit n r k m (coinList ω)).length ≤ Q := by
      have := length_encInit_le n r k m (N := nCopies m * Co.N n r k) ω
      have : nCopies m * Co.N n r k ≤ nCopies m * Wm C₀ c₀ n r k := Nat.mul_le_mul_left _ hNW
      simp only [hQdef, Qb]
      omega
    refine le_trans ?_ (hS1.trans (SB _ _ (by omega) (by omega)))
    exact space_arith Ki _ _ Q hin hphi
  ·
    intro y B Δ hB
    dsimp only
    simp only [← hm]
    obtain ⟨hrun, hspace⟩ := hMu r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ
      (updModsGF_pos Co hpos Cp cp n r k m _ y B Δ)
    rw [updModsGF_updPrefix, updHGF_updPrefix, updHG_eq Co hpos Cp cp n r k m _ y B hB Δ] at hrun
    have hpre : (LS.updPrefix r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ).length ≤ Q := by
      rw [length_updPrefix]
      have := hst (PR.bitsOf ω) y
      have := length_encSet_le B
      simp only [hQdef, Qb]
      omega
    have hx : (encUpd r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ).length =
        (LS.updPrefix r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ).length +
          (2 * Nat.size Δ.natAbs + 1) := by
      rw [LS.encUpd_eq, List.length_append, Turing.MultiTapeTM.length_frame, Nat.size_eq_bits_len]
    refine ⟨LS.runsWithin_mono hrun ?_, LS.spaceWithin_mono hspace ?_⟩
    · refine le_trans ?_ ((hT4 (Nat.size Δ.natAbs)).trans
        (TB _ _ _ (by omega) (by omega)))
      rw [hx]
      exact upd_time_arith Cu du _ _ Q hpre
    · have := hS4.trans (SB _ _ (by omega) (by omega))
      have := Nat.mul_le_mul_left Cu (show (LS.updPrefix r k m (skB Co Cp cp n r k m
        (PR.bitsOf ω) y) B Δ).length + 1 ≤ Q + 1 by omega)
      omega
  ·
    intro y y'
    have h := hMs (n, r, k, m, skT Co Cp cp n r k m (PR.bitsOf ω) y,
      skT Co Cp cp n r k m (PR.bitsOf ω) y')
    rw [subTF_skT, encSubT_eq, subT_eq Co hpos, ← skB_eq, ← skB_eq, ← skB_eq] at h
    have hin : (encSub n r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y)
        (skB Co Cp cp n r k m (PR.bitsOf ω) y')).length ≤ Q := by
      have := hst (PR.bitsOf ω) y
      have := hst (PR.bitsOf ω) y'
      have e1 : ∀ s : List Bool, (HypRecov.encBits s).length = 2 * s.length + 1 :=
        fun s => Turing.MultiTapeTM.length_frame s
      simp only [encSub, List.length_append, e1]
      simp only [hQdef, Qb]
      omega
    refine ⟨LS.runsWithin_mono h.1 ?_, LS.spaceWithin_mono h.2 ?_⟩
    · refine le_trans ?_ (hT2.trans (TB _ _ _ (by omega) (by omega)))
      exact time_arith Ks _ _ Q ds hin hphi
    · have := hS2.trans (SB _ _ (by omega) (by omega))
      show Ks * (_ + (phiP Cp cp n r k m + _ + 1) + 1) ≤ _
      have := space_arith Ks _ _ Q hin hphi
      omega
  ·
    intro y
    exact ⟨_, hdecrun (PR.bitsOf ω) y⟩
  ·
    intro E hE σ hσ
    refine le_trans (PR.coinProb_mono fun ω hω => ?_)
      (decT_prob Co Cp cp n r k (net σ) (FIN.canonOut E k) (hprob n r k hr hrn hk E hE σ hσ) η hη)
    intro heq
    apply hω
    refine ⟨FIN.canonOut E k, ?_, FIN.canonOut_correct E k⟩
    have := (hdecrun (PR.bitsOf ω) (net σ)).1
    rw [heq] at this
    exact this
end HypRecov.TOPF

end


