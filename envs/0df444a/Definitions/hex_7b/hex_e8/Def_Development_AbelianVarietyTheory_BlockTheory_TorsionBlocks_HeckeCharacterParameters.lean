-- Prove2me | Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:45:24.557992+00:00
-- url     : https://prove2.me/theorems/7be87bfd-14ee-451c-a1ac-cb161abe325e
-- title:
--   Hecke Character Parameters
-- statement:
--   Definitions and structural lemmas for Hecke Character Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/HeckeCharacterParameters.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts
open Formalism.BasicNotions.TH MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
def nextRow {l : ℕ} (a : Fin l → ℕ) (i : Fin l) : ℕ :=
  if h : i.1 + 1 < l then a ⟨i.1 + 1, h⟩ else 0
def minorProd {R : Type} [CommRing R] {n l : ℕ} (a : Fin l → ℕ) (y : Matrix (Fin n) (Fin l) R)
    (row : ∀ i : Fin l, Fin (i.1 + 1) → Fin n) : R :=
  ∏ i : Fin l, (y.submatrix (row i) (Fin.castLE i.2)).det ^ (a i - nextRow a i)
def topRows {n l : ℕ} (h : l ≤ n) (i : Fin l) (c : Fin (i.1 + 1)) : Fin n := ⟨c.1, by omega⟩
def botRows {n l : ℕ} (h : l ≤ n) (i : Fin l) (c : Fin (i.1 + 1)) : Fin n := ⟨n - (i.1 + 1) + c.1, by omega⟩
def zPlus (p q n : ℕ) : Matrix (Fin n) (Fin p) (Pol p q n 0) :=
  Matrix.of fun c a => MvPolynomial.X (Sum.inl a, Sum.inl c)
def zMinus (p q n : ℕ) : Matrix (Fin n) (Fin q) (Pol p q n 0) :=
  Matrix.of fun c b => MvPolynomial.X (Sum.inr b, Sum.inl c)
def delta {p q n : ℕ} (h : p + q < n) (ap : Fin p → ℕ) (am : Fin q → ℕ) : Pol p q n 0 :=
  minorProd ap (zPlus p q n) (topRows (by omega)) * minorProd am (zMinus p q n) (botRows (by omega))
def wtK {p q : ℕ} (n : ℕ) (ap : Fin p → ℕ) (am : Fin q → ℕ) : Ix p q → ℚ
  | .inl i => (ap i : ℚ) + (n : ℚ) / 2
  | .inr j => -(am j.rev : ℚ) - (n : ℚ) / 2
def wtExt {p q : ℕ} (n : ℕ) (ap : Fin p → ℕ) (am : Fin q → ℕ) : Ix p q → ℚ
  | .inl i => (ap i : ℚ) + (n : ℚ) / 2
  | .inr j => -(am j : ℚ) - (n : ℚ) / 2
def wtH {p q : ℕ} (n : ℕ) (ap : Fin p → ℕ) (am : Fin q → ℕ) : Ix n 0 → ℚ
  | .inl c => (if h : c.1 < p then (ap ⟨c.1, h⟩ : ℚ)
      else if h' : c.rev.1 < q then -(am ⟨c.rev.1, h'⟩ : ℚ) else 0) + ((p : ℚ) - (q : ℚ)) / 2
  | .inr c => c.elim0
def hcParam {p q : ℕ} (n : ℕ) (ap : Fin p → ℕ) (am : Fin q → ℕ) : Ix p q → ℚ
  | .inl i => (ap i : ℚ) + ((p : ℚ) - ((i.1 : ℚ) + 1)) + (((n : ℚ) - p - q) + 1) / 2
  | .inr l => -(am l.rev : ℚ) - ((l.1 : ℚ) + 1) - (((n : ℚ) - p - q) - 1) / 2
def KilledByLower {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (v : V) : Prop :=
  ∀ (a : Fin p) (b : Fin q), act (Eab (Sum.inr b) (Sum.inl a)) v = 0
def IsLowestType {p q : ℕ} (M : GKMod p q) (Λ : Ix p q → ℚ) (W : Submodule ℂ M.V) : Prop :=
  IrrGK M ∧ FiniteDimensional ℂ W ∧ KStable M.act W ∧
  (∀ N : Submodule ℂ M.V, N ≤ W → KStable M.act N → N = ⊥ ∨ N = W) ∧
  (∃ e ∈ W, IsHW M.act Λ e) ∧
  (∀ e, e ∈ W ↔ OfType M.act Λ e) ∧
  (∀ e ∈ W, KilledByLower M.act e) ∧
  GlobalTheory.FockAlg.genSub M.act (W : Set M.V) = ⊤ ∧
  (∀ (μ : Ix p q → ℚ) (x : M.V), x ≠ 0 → x ∈ wtSub M.act μ →
    ∃ m : ℕ, ∑ i, μ (Sum.inl i) = ∑ i, Λ (Sum.inl i) + m ∧ (m = 0 ↔ x ∈ W))
def HasParam {p q : ℕ} {T : GrpData p q} (D : DSRep T) (lam : Ix p q → ℚ) : Prop :=
  IsParam lam ∧ Module.finrank ℂ ↥(hwSub D.HK.act (blattner lam)) = 1 ∧
  (∀ x, casimir D.HK.act x = (((normSq lam - rhoSq (p + q) : ℚ)) : ℂ) • x) ∧
  GlobalTheory.FockAlg.ConeTypes D.HK lam
def decay {p q : ℕ} (n : ℕ) (X : Mat p q) : ℝ :=
  ∏ i ∈ Finset.range (min p q),
    (Real.cosh ((Matrix.toEuclideanLin X.toBlocks₁₂).singularValues i) ^ n)⁻¹
section Maps
variable {p q n : ℕ} {T0 : GrpData (p * n + q * 0) (p * 0 + q * n)} {T1 : GrpData p q} {T2 : GrpData n 0}
def IsKIntw (F : FockData T0 T1 T2) (M1 : GKMod p q) (W : Submodule ℂ M1.V) (M : GKMod n 0)
    (io : W ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0) : Prop :=
  (∀ Z, IsKC Z → ∀ (e e' : W) (v : M.V), (e' : M1.V) = M1.act Z e →
    F.act1 Z (io (e ⊗ₜ v)) = io (e' ⊗ₜ v)) ∧
  ∀ Y (e : W) (v : M.V), F.act2 Y (io (e ⊗ₜ v)) = io (e ⊗ₜ M.act Y v)
def IsGIntw (F : FockData T0 T1 T2) (M1 : GKMod p q) (M : GKMod n 0)
    (I : M1.V ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0) : Prop :=
  (∀ Z x v, F.act1 Z (I (x ⊗ₜ v)) = I (M1.act Z x ⊗ₜ v)) ∧
  ∀ Y x v, F.act2 Y (I (x ⊗ₜ v)) = I (x ⊗ₜ M.act Y v)
def HarmonicMaps (F : FockData T0 T1 T2) (D : DSRep T1) (W : Submodule ℂ D.HK.V) (τ : URep T2)
    (M : GKMod n 0) (j : M.V →ₗ[ℂ] τ.H) (Δ : Pol p q n 0) (e0 : W) (v0 : M.V)
    (io : W ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0) (I : D.HK.V ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0) : Prop :=

  (io (e0 ⊗ₜ v0) = Δ) ∧

  (IsKIntw F D.HK W M io) ∧

  (∀ io', IsKIntw F D.HK W M io' → io' (e0 ⊗ₜ v0) = Δ → io' = io) ∧

  (∀ k ∈ T1.Kset, ∀ (h : T2.G) (e e' : W) (v v' : M.V),
    D.ι e' = D.U.π k (D.ι e) → j v' = τ.π h (j v) →
    F.π (k, h) (F.ι (io (e ⊗ₜ v))) = F.ι (io (e' ⊗ₜ v'))) ∧

  (∀ (e e' : W) (v v' : M.V), inner ℂ (F.ι (io (e' ⊗ₜ v'))) (F.ι (io (e ⊗ₜ v))) =
    ((‖F.ι Δ‖ ^ 2 : ℝ) : ℂ) * inner ℂ (D.ι e') (D.ι e) * inner ℂ (j v') (j v)) ∧

  (∀ y, KilledByLower F.act1 (io y)) ∧

  (∀ (e : W) (v : M.V), I ((e : D.HK.V) ⊗ₜ v) = io (e ⊗ₜ v)) ∧

  (IsGIntw F D.HK M I) ∧

  (∀ I', IsGIntw F D.HK M I' → (∀ (e : W) (v : M.V), I' ((e : D.HK.V) ⊗ₜ v) = io (e ⊗ₜ v)) →
    I' = I) ∧

  (∀ v : M.V, v ≠ 0 →
    Function.Injective (fun x : D.HK.V => I (x ⊗ₜ v)) ∧
    Set.range (fun x : D.HK.V => I (x ⊗ₜ v)) =
      (GlobalTheory.FockAlg.genSub F.act1 (Set.range fun e : W => io (e ⊗ₜ v)) : Set (Pol p q n 0))) ∧

  (∀ (x x' : D.HK.V) (v v' : M.V), inner ℂ (F.ι (I (x' ⊗ₜ v'))) (F.ι (I (x ⊗ₜ v))) =
    ((‖F.ι Δ‖ ^ 2 : ℝ) : ℂ) * inner ℂ (D.ι x') (D.ι x) * inner ℂ (j v') (j v)) ∧

  (∀ (h : T2.G) (x : D.HK.V) (v v' : M.V), j v' = τ.π h (j v) →
    F.π (1, h) (F.ι (I (x ⊗ₜ v))) = F.ι (I (x ⊗ₜ v'))) ∧

  (∀ v : M.V, ∃ J : D.U.H →L[ℂ] F.H, (∀ x, J (D.ι x) = F.ι (I (x ⊗ₜ v))) ∧
    ∀ g y, F.π (g, 1) (J y) = J (D.U.π g y)) ∧

  (∀ (g : T1.G) (e e' : W) (v v' : M.V),
    inner ℂ (F.ι (io (e' ⊗ₜ v'))) (F.π (g, 1) (F.ι (io (e ⊗ₜ v)))) =
      ((‖F.ι Δ‖ ^ 2 : ℝ) : ℂ) * inner ℂ (D.ι e') (D.U.π g (D.ι e)) * inner ℂ (j v') (j v)) ∧

  (∀ (e e' : W) (v : M.V), ‖D.ι e‖ = 1 → ‖D.ι e'‖ = 1 → ‖j v‖ = 1 →
    Integrable (fun g => inner ℂ (F.ι (io (e' ⊗ₜ v))) (F.π (g, 1) (F.ι (io (e ⊗ₜ v)))) *
      star (inner ℂ (D.ι e') (D.U.π g (D.ι e)))) T1.haar ∧
    ∫ g, inner ℂ (F.ι (io (e' ⊗ₜ v))) (F.π (g, 1) (F.ι (io (e ⊗ₜ v)))) *
      star (inner ℂ (D.ι e') (D.U.π g (D.ι e))) ∂T1.haar = ((‖F.ι Δ‖ ^ 2 / D.fdeg : ℝ) : ℂ))
end Maps
def IsCompactType {n : ℕ} {T : GrpData n 0} (τ : URep T) (M : GKMod n 0) (j : M.V →ₗ[ℂ] τ.H)
    (Λ' : Ix n 0 → ℚ) (v0 : M.V) : Prop :=
  IrrU τ ∧ IsHCMod τ M j ∧ IsHW M.act Λ' v0 ∧ ‖j v0‖ = 1
def HarmonicModule : Prop :=
  ∀ (p q n : ℕ) (hn : p + q < n), 1 ≤ p + q →
  ∀ (ap : Fin p → ℕ) (am : Fin q → ℕ), Antitone ap → Antitone am → (∀ i, 1 ≤ ap i) → (∀ i, 1 ≤ am i) →
  ∀ (T0 : GrpData (p * n + q * 0) (p * 0 + q * n)) (T1 : GrpData p q) (T2 : GrpData n 0)
    (F : FockData T0 T1 T2),
  ∃ (D : DSRep T1) (W : Submodule ℂ D.HK.V),
    IsLowestType D.HK (wtK n ap am) W ∧
    blattner (hcParam n ap am) = wtK n ap am ∧ HasParam D (hcParam n ap am) ∧
    (∀ k₁ ∈ T1.Kset, ∀ k₂ ∈ T1.Kset, ∀ X ∈ pR p q, ∀ e e' : W,
      ‖inner ℂ (D.ι e') (D.U.π (k₁ * T1.expt X * k₂) (D.ι e))‖ ≤ decay n X * ‖D.ι e‖ * ‖D.ι e'‖) ∧
    (∃ e0 : W, (e0 : D.HK.V) ∈ wtSub D.HK.act (wtExt n ap am) ∧ ‖D.ι e0‖ = 1) ∧
    (∃ (τ : URep T2) (M : GKMod n 0) (j : M.V →ₗ[ℂ] τ.H) (v0 : M.V), IsCompactType τ M j (wtH n ap am) v0) ∧
    ∀ (τ : URep T2) (M : GKMod n 0) (j : M.V →ₗ[ℂ] τ.H) (v0 : M.V), IsCompactType τ M j (wtH n ap am) v0 →
    ∀ e0 : W, (e0 : D.HK.V) ∈ wtSub D.HK.act (wtExt n ap am) → ‖D.ι e0‖ = 1 →
      ∃ (io : W ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0) (I : D.HK.V ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0),
        HarmonicMaps F D W τ M j (delta hn ap am) e0 v0 io I
example (a b : ℕ) : delta (p := 1) (q := 1) (n := 3) (by norm_num) (fun _ => a) (fun _ => b) =
    MvPolynomial.X (Sum.inl 0, Sum.inl 0) ^ a * MvPolynomial.X (Sum.inr 0, Sum.inl 2) ^ b := by
  simp [delta, minorProd, nextRow, zPlus, zMinus, topRows, botRows]
example (p q n : ℕ) : decay n (0 : Mat p q) = 1 := by
  have : (0 : Mat p q).toBlocks₁₂ = 0 := rfl
  simp [decay, this]
end GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts
end


