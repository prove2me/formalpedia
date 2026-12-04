-- Prove2me | Definitions.hex_76.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiUnitOnOfNeUniv
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiUnitOnOfNeUniv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:06.531684+00:00
-- url     : https://prove2.me/theorems/76283b45-a517-5533-ac95-ba30427e0736
-- title:
--   Psi Unit On Of Ne Univ
-- statement:
--   Definitions and structural lemmas for Psi Unit On Of Ne Univ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PsiUnitOnOfNeUniv.lean

import Mathlib
import Definitions.hex_4d.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_DVRSplitting
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DVRSplitting_IsFinUnram_map_maximalIdeal
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_isAdicComplete_map_of_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DvrDataCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke
section Ext
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
theorem isFinUnram_of (W : UnramExt V) : DVRSplitting.IsFinUnram V W.W := ⟨W.inj, W.fin, W.unram⟩
theorem complete_of (hV : IsAdicComplete (maximalIdeal V) V) {W : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Algebra V W] (h : DVRSplitting.IsFinUnram V W) : IsAdicComplete (maximalIdeal W) W := by
  have := h.2.1
  rw [← h.map_maximalIdeal.2]
  exact isAdicComplete_map_of_finite (maximalIdeal V) W
def bundle (hV : IsAdicComplete (maximalIdeal V) V) (W : Type) [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Algebra V W] (h : DVRSplitting.IsFinUnram V W) : UnramExt V :=
  { W := W, fin := h.2.1, inj := h.1, unram := h.2.2, complete := complete_of hV h }
def extEquiv (hV : IsAdicComplete (maximalIdeal V) V) : UnramExt V ≃
    Σ' (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (_ : Algebra V W),
      DVRSplitting.IsFinUnram V W where
  toFun W := ⟨W.W, W.ring, W.dom, W.dvr, W.alg, isFinUnram_of W⟩
  invFun x := @bundle V _ _ _ hV x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl
end Ext
section Move
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end Move
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
def DataWhereSplit (Y : Model Xo c β) : Prop :=
  ∀ (P : ValPt Y) (W : UnramExt P.V) (t : SAB H (Sp W.W)) (_ : SABMap t Y.t (P.ξ W)), SplitOver W t → DvrDataOver P W t
end GlobalTheory.DvrDataCompare


