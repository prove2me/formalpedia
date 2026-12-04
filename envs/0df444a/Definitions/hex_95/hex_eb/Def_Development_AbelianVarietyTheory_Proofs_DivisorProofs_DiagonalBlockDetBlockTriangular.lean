-- Prove2me | Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:16:07.453863+00:00
-- url     : https://prove2.me/theorems/95eb17c8-4dda-5422-bb9d-d7249e631d88
-- title:
--   Diagonal Block Det Block Triangular
-- statement:
--   Definitions and structural lemmas for Diagonal Block Det Block Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
abbrev fr {A : Type} [CommRing A] {m n : ℕ} (β' : GL (Fin m) A) (β : GL (Fin n) A) (x : Matrix (Fin m) (Fin n) A) :
    Matrix (Fin m) (Fin n) A := (β'⁻¹).val * x * β.val
section Cosets
variable {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
  {β : GL (Fin n) (EAf D)} {β' : GL (Fin m) (EAf D)}
end Cosets
section Grid
variable {G : GridData L sc} (B : Frames G) (t : T) (w : Pl D.host.E)
end Grid
section Red
variable {S κ K : Type} [CommRing S] [CommRing κ] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {φ : S →+* κ} {ψ : S →+* K}
variable (φ ψ) in

structure IsRed : Prop where
  field : IsField κ
  int : ∀ s, ψ s ∈ 𝒪[K]
  ker : ∀ s, φ s = 0 ↔ valuation K (ψ s) < 1
variable (φ ψ) in

def Compat (c : κˣ →* ℂˣ) (μ : Kˣ →* ℂˣ) : Prop := ∀ (s : S) (u : κˣ) (k : Kˣ), u = φ s → k = ψ s → c u = μ k
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem Compat.det {c : κˣ →* ℂˣ} {μ : Kˣ →* ℂˣ} (h : Compat φ ψ c μ) {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n S) {u : κˣ} {k : Kˣ} (hu : u = (M.map φ).det) (hk : k = (M.map ψ).det) : c u = μ k :=
  h M.det u k (hu.trans (φ.map_det M).symm) (hk.trans (ψ.map_det M).symm)
variable {r t : ℕ}
def IsIx {j a : ℕ} (e : Ix (Fin r) (Fin t) j ≃ Fin a) : Prop :=
  a = r + j * t ∧ (∀ i, (e (.inl i)).val = i.val) ∧ ∀ c s, (e (.inr (c, s))).val = r + (s.val + t * c.val)
theorem IsIx.blkOf {j a : ℕ} {e : Ix (Fin r) (Fin t) j ≃ Fin a} (h : IsIx e) (i : Ix (Fin r) (Fin t) j) :
    blkOf r t (e i) = i.blk := by
  rcases i with i | ⟨c, s⟩
  · rw [Formalism.L2.DIV.blkOf, if_pos (by rw [h.2.1]; exact i.2)]; rfl
  · rw [Formalism.L2.DIV.blkOf, h.2.2, if_neg (by omega), Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ s.pos,
      Nat.div_eq_of_lt s.2, zero_add]; rfl
variable {j j' a b : ℕ} {ea : Ix (Fin r) (Fin t) j ≃ Fin a} {eb : Ix (Fin r) (Fin t) j' ≃ Fin b}
def TopCond (t : ℕ) (hr : r ≤ a) (y : Matrix (Fin b) (Fin a) κ) (g : GL (Fin a) κ) : Prop :=
  g.val = topL a y ∧ g ∈ blockTri (blkOf r t) ∧ upperLeftBlock hr g = 1
variable {eb : Ix (Fin r) (Fin t) (j + 1) ≃ Fin b}
variable {μ : ℕ → Kˣ →* ℂˣ} (hμ : ∀ c, IsTame (μ c))
end Red
def cptO (w : Pl D.host.E) : OA D →+* Kw w := (cpt (D := D) w).comp (OA D).subtype
section Steps
variable (G : GridData L sc) (t : T) (w : Pl D.host.E)
def ixOf {j a : ℕ} (h : a = D.R.r + j * D.R.t) : Ix (Fin D.R.r) (Fin D.R.t) j ≃ Fin a :=
  (ixFin G t w j).trans (finCongr (by change D.R.r + j * D.R.t + 0 * sLen D = a; rw [zero_mul, add_zero, h]))
end Steps
theorem rank_Yc {j : ℕ} (hj : j ≤ D.R.m) : (Yc D j).rank = D.R.r + j * D.R.t :=
  (D.sp.Y_rank _ (min_le_right _ _)).trans (by rw [min_eq_left hj]; rfl)
end GlobalTheory.FunObj.Comparison₂
end


