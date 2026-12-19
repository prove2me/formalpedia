-- Prove2me | Definitions.hex_9e.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:41:02.35131+00:00
-- url     : https://prove2.me/theorems/9e20c5bb-3294-5ec2-95ae-1634c8ba9d31
-- title:
--   FNonneg
-- statement:
--   Definitions and structural lemmas for FNonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/FNonneg.lean

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_c0.hex_9d.Thm_GlobalTheory_LineHeight_c_pos
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
namespace UpperTheory.V.Lit.Geo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def BddDer (φ : Sm E a) : Prop :=
  ∀ (X : Lie E a) (l : List (Lie E a)), ∃ C : ℝ, ∀ g, ‖(((X :: l).map (lie E a)).prod φ).1 g‖ ≤ C
structure IsStep (U : Subgroup (GL (Fin a) (Af E))) (f : GA E a → ℝ) (Y : GA E a → Herm E a) (C c f₀ : ℝ) : Prop where
  c_pos : 0 < c
  f_sm : ∃ φ : Sm E a, (∀ g, φ.1 g = f g) ∧ BddDer φ
  f_left : ∀ γ t g, f (ratGL E a γ * splitCentre E a t * g) = f g
  f_cpt : ∀ (k : Kinf E a) g, f (g * infGL E a (Unitary.toUnits k)) = f g
  f_lev : ∀ u ∈ U, ∀ g, f (g * finGL E a u) = f g
  f_nonneg : ∀ g, 0 ≤ f g
  f_le : ∀ g, f g ≤ C * (1 + Real.log (qht g))
  le_f : ∀ g, Real.log (qht g) ≤ C * (1 + f g)
  Y_sm : ∀ i j w, ∃ φ : Sm E a, (∀ g, φ.1 g = (Y g).1 i j w) ∧ BddDer φ
  Y_left : ∀ γ t g, Y (ratGL E a γ * splitCentre E a t * g) = Y g
  Y_cpt : ∀ (k : Kinf E a) g, adHerm k (Y (g * infGL E a (Unitary.toUnits k))) = Y g
  Y_lev : ∀ u ∈ U, ∀ g, Y (g * finGL E a u) = Y g
  root : ∀ g (t : ℝ), |t| ≤ 1 → ∃ h : GL (Fin a) (Cinf E), h.val * star h.val = 1 + t • (Y g).1 ∧
    ‖toL h.val‖ ≤ C ∧ ‖toL (h⁻¹).val‖ ≤ C
  up : ∀ g (h : GL (Fin a) (Cinf E)), f₀ ≤ f g → h.val * star h.val = 1 + (Y g).1 → f g + c ≤ f (g * infGL E a h)
  down : ∀ g (h : GL (Fin a) (Cinf E)), f₀ ≤ f g → h.val * star h.val = 1 - (Y g).1 → f (g * infGL E a h) ≤ f g - c
  near : ∀ g (t : ℝ) (h : GL (Fin a) (Cinf E)), |t| ≤ 1 → h.val * star h.val = 1 + t • (Y g).1 →
    |f (g * infGL E a h) - f g| ≤ C
def StepEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ U : Subgroup (GL (Fin a) (Af E)),
    IsCompact (U : Set (GL (Fin a) (Af E))) → ∃ f Y C c f₀, IsStep U f Y C c f₀
end UpperTheory.V.Lit.Geo


