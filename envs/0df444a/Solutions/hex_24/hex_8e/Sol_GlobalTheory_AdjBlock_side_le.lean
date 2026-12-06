-- Prove2me | solution 1 for GlobalTheory.AdjBlock.side_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:56.985488+00:00
-- url     : https://prove2.me/submissions/a71eabef-d1bb-481c-b464-fefbb923a8f6

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le
import Theorems.hex_07.hex_17.Thm_Formalism_L2_Col_hasBlocks_map
import Theorems.hex_6d.hex_fe.Thm_Formalism_L2_Col_map_blockPoly
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_AdjBlock_blocks_spec
import Theorems.hex_c6.hex_f6.Thm_GlobalTheory_AdjBlock_coeff_heckePolyOf
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_AdjBlock_comap_eigSum_le
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AdjBlock_exists_cx
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_AdjBlock_ext_of_span
import Theorems.hex_29.hex_02.Thm_GlobalTheory_AdjBlock_heckePolyOf_eigOf
import Theorems.hex_19.hex_4e.Thm_GlobalTheory_AdjBlock_injective_of_li
import Theorems.hex_ea.hex_a0.Thm_GlobalTheory_AdjBlock_mem_hPart
import Theorems.hex_83.hex_27.Thm_GlobalTheory_AdjBlock_model_dcOp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_AdjBlock_model_form
import Theorems.hex_ff.hex_f8.Thm_GlobalTheory_AdjBlock_natDegree_heckePolyOf
import Theorems.hex_29.hex_8e.Thm_GlobalTheory_AdjBlock_polOf_apply
import Theorems.hex_70.hex_01.Thm_GlobalTheory_NormalFamily_maxGenEigenspace_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
section Eig
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
end Eig
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
section Eig
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
end Eig
end Formalism.L2.Col
end
end
section
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
namespace GlobalTheory.AdjBlock
section Core
variable {K V H E Pl : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {σ : K →+* ℂ} {j : V →ₛₗ[σ] H} {ι : Type} [Fintype ι] {b : Module.Basis ι K V}
theorem comap_range_adjoint_le_blockSum (hli : LinearIndependent ℂ fun i => j (b i))
    (hsp : Submodule.span ℂ (Set.range j) = ⊤) {op : Pl × ℕ → Module.End K V} (hc : Col.PairComm op)
    (hs : Col.SplitOver op) {n r t : ℕ} {q : Pl → ℕ} (hq : ∀ P, 0 < q P) {bl : List (Pl → K)}
    (hn : n = r + bl.length * t) (h0 : ∀ P, op (P, 0) = 1) (hz : ∀ P k, n < k → op (P, k) = 0)
    (Θ : H →ₗ[ℂ] E) {T : Pl × ℕ → Module.End ℂ E} (hT0 : ∀ P, T (P, 0) = 1) (hTc : Col.PairComm T)
    (hTn : ∀ i, Commute (T i) (LinearMap.adjoint (T i))) (s : Pl → ℂ)
    (hup : ∀ (c : Pl × ℕ → ℂ) (e : E), (∀ i, T i e = c i • e) → ∀ P k, 1 ≤ k → k ≤ n → ∀ U : Module.End ℂ H,
      (∀ v, U (j v) = j (op (P, k) v)) → U (LinearMap.adjoint Θ e) =
        eigOf (q P) ((Col.heckePoly r q c P).comp (C (s P) * X) *
          ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map σ) k • LinearMap.adjoint Θ e) :
    (LinearMap.range (LinearMap.adjoint Θ)).comap j ≤ Col.blockSum n q t bl op := by
  choose U hU using fun i => exists_cx hli hsp (op i)
  have hd : (Col.eigSum U (Col.HasBlocks n q t (bl.map fun ν P => σ (ν P)))).comap j ≤
      Col.eigSum op (Col.HasBlocks n q t bl) :=
    comap_eigSum_le (injective_of_li hli) hsp hU hc hs fun x hx => (Col.hasBlocks_map σ n q t bl x).1 hx
  refine le_trans (Submodule.comap_mono ?_) hd
  have htop : ⨆ c, Col.eigAt T c = ⊤ :=
    Col.iSup_eigAt_eq_top hTc fun i => Module.End.iSup_maxGenEigenspace_eq_top (T i)
  rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
  refine iSup_le fun c => ?_
  rintro _ ⟨e, he, rfl⟩
  by_cases he0 : e = 0
  · rw [he0, map_zero]; exact Submodule.zero_mem _
  have hce : ∀ i, T i e = c i • e := fun i => by
    have := Col.eigAt_le T c i he
    rwa [NormalFamily.maxGenEigenspace_eq (hTn i), Module.End.mem_eigenspace_iff] at this
  have hc0 : ∀ P, c (P, 0) = 1 := fun P => by
    have := hce (P, 0)
    rw [hT0, Module.End.one_apply] at this
    exact smul_left_injective ℂ he0 (by simpa using this.symm)
  obtain ⟨g, hg⟩ : ∃ g : Pl → ℂ[X], ∀ P, g P = (Col.heckePoly r q c P).comp (C (s P) * X) *
    ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map σ := ⟨_, fun _ => rfl⟩
  have hdeg : ∀ P, (g P).natDegree ≤ n := fun P => by
    rw [hg]
    refine natDegree_mul_le.trans ?_
    rw [hn]
    refine add_le_add (natDegree_comp_le.trans ?_) (natDegree_map_le.trans (blocks_spec bl P _ t).1)
    have h1 : (C (s P) * X).natDegree ≤ 1 := by compute_degree
    exact (Nat.mul_le_mul (natDegree_heckePolyOf _ _ _) h1).trans (by simp)
  have hg0 : ∀ P, (g P).coeff 0 = 1 := fun P => by
    rw [hg, mul_coeff_zero, coeff_map, (blocks_spec bl P _ t).2, map_one, mul_one, coeff_zero_eq_eval_zero, eval_comp]
    simp only [eval_mul, eval_C, eval_X, mul_zero]
    rw [← coeff_zero_eq_eval_zero, Col.heckePoly, coeff_heckePolyOf, if_pos (Nat.zero_le _), hc0]
    simp
  refine Col.eigAt_le_eigSum (x := fun i => eigOf (q i.1) (g i.1) i.2) (fun P => ?_)
    (Col.mem_eigAt_of_forall_apply ?_)
  · show _ ∣ Col.heckePolyOf n (q P) (eigOf (q P) (g P))
    rw [heckePolyOf_eigOf (hq P) (hdeg P)]
    refine Dvd.intro_left ((Col.heckePoly r q c P).comp (C (s P) * X)) ?_
    simp only [hg, Polynomial.map_list_prod, List.map_map, Function.comp_def, Col.map_blockPoly]
  · rintro ⟨P, k⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : U (P, 0) = 1 := ext_of_span hsp fun v => by rw [hU, h0]; rfl
      rw [this]
      simp [eigOf, hg0]
    · by_cases hkn : k ≤ n
      · show _ = eigOf (q P) (g P) k • _
        rw [hg]
        exact hup c e hce P k hk hkn _ (hU _)
      · have : U (P, k) = 0 := ext_of_span hsp fun v => by rw [hU, hz P k (by omega)]; simp
        rw [this]
        simp [eigOf, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg P) (not_le.1 hkn))]
end Core
end GlobalTheory.AdjBlock
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {G Pl0 : Type} [Group G] [Fintype G] {V Y : HSp D} {c : CoefA V} {β : GL (Fin V.rank) (EAf D)}
    {L : LevDat D.host.E ℂ V.rank} {pl : Pl0 → Pl D.host.E} {ok : Set Pl0} {S : CSD D.what₂.LL}
    {act : Representation D.what₂.LL G S.Forms} {op : ok × ℕ → Module.End D.what₂.LL S.Forms}
    (B : Bridge.SideReal D V (Bridge.envOf c.coef (levEnvOf V β L pl ok)) S act op fun i => i.2)
    (N : HMod (Bridge.Gf V → c.W))
    (hN : N.Is (Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ)
      (Bridge.adInner (Bridge.ratF V) (levEnv V β L).J B.pres.y))
    {j : S.Forms →ₛₗ[D.what₂.embLL] N.H} (hj : ∀ x, N.e (j x) = B.pres.extL x)
    (hc : Col.PairComm op) (hs : Col.SplitOver op) {q : Pl0 → ℕ} (hq : ∀ P : ok, 0 < q P) {t n : ℕ}
    {bl : List (ok → D.what₂.LL)} (hV : V.rank = n) (hn : n = Y.rank + bl.length * t)
    (hdeg : ∀ P, op (P, 0) = 1 ∧ ∀ k, V.rank < k → op (P, k) = 0)
    {SY : D.what₂.Tau → SPar} {M : DSModel Y SY} {J : Subgroup (GA D Y)} {H : HMod (MMap M)}
    (hT : HeckeNormal M J H ok pl) (Θ : N.H →ₗ[ℂ] H.H) (s : ok → ℂ)
    (hup : ∀ f : Pl0 → ℂ[X], (∀ P ∈ ok, (f P).natDegree ≤ Y.rank) → ∀ e : H.H, H.e e ∈ hPart M J ok pl q f →
      IsDefEig V (levEnv V β L).J ok pl q (fun P => (f P).comp (C (s P) * X) *
        ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map D.what₂.embLL) (N.e (LinearMap.adjoint Θ e))) :
    (LinearMap.range (LinearMap.adjoint Θ)).comap j ≤ Col.blockSum n (fun P : ok => q P) t bl op := by
  subst hV
  have hf := model_form (W := c.W) (ι := Bridge.ratF V) (ρ := c.coef.ρ) (J := (levEnv V β L).J) (χ := (levEnv V β L).χ)
    B.pres N hN hj
  obtain ⟨T, hT0, hTt, hTc, hTn⟩ := hT
  refine comap_range_adjoint_le_blockSum (r := Y.rank) (q := fun P : ok => q P) hf.1 hf.2.1 hc hs hq hn
    (fun P => (hdeg P).1) (fun P => (hdeg P).2) Θ hT0 hTc hTn s ?_
  intro x e he P k hk1 hk U hU
  have h0 : ∀ P ∈ ok, (polOf ok Y.rank q x P).natDegree ≤ Y.rank := fun P hP => by
    have h : polOf ok Y.rank q x P = _ := polOf_apply ok Y.rank q x ⟨P, hP⟩
    rw [h]
    exact natDegree_heckePolyOf _ _ _
  have h3 := hup (polOf ok Y.rank q x) h0 e (mem_hPart hq hTt he) (P, k) hk1 hk _ (B.hecke.hx_ok (P, k) ⟨hk1, hk⟩) _
    (B.hecke.hA_loc (P, k) ⟨hk1, hk⟩) (B.hecke.hDC (P, k) ⟨hk1, hk⟩)
  have h4 := (model_dcOp (W := c.W) (ι := Bridge.ratF V) (ρ := c.coef.ρ) (J := (levEnv V β L).J) (χ := (levEnv V β L).χ)
    B.pres N hN hj (B.hecke.op_eq (P, k) ⟨hk1, hk⟩) hU _).trans h3
  simp only [polOf_apply] at h4
  have hinj : Function.Injective N.e := hN.1
  exact hinj (h4.trans (N.e.map_smul _ _).symm)
