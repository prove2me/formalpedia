-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.phiVal_famV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:22.349962+00:00
-- url     : https://prove2.me/submissions/adbf3a04-0915-40ed-98e5-f53674f34243

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_Ex_FamVal_toStk_vF
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_Ex_FamVal_pt_fst
import Theorems.hex_fc.hex_ce.Thm_GlobalTheory_Ex_FamVal_pt_tr
import Theorems.hex_ed.hex_54.Thm_GlobalTheory_Ex_FamVal_uVal_eq
import Theorems.hex_8a.hex_1c.Thm_GlobalTheory_Ex_FamVal_famV_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_pt_fst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.FamVal
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)
namespace GlobalTheory.Ex.FamVal
theorem _root_.solution {k : ℕ} {p : QkPt D F k} {q : N.QT k} (hp : ν.QPt p q)
    {w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))} {wv : Fˣ}
    (hw : (wv : F) = vF w (𝟙 (Sp F)) ν.J) {s t : Fam D F k} {f : N.X → N.A → F} (h : ν.FamV s f)
    (ht : PhiVal p w s.s t.s) : ν.FamV t (N.phi q wv f) := by
  let z : Sp F := IsLocalRing.closedPoint F
  have hJ := good ν z
  have H := (famV_iff ν z s f).1 h
  obtain ⟨h₁, h₂, h₃⟩ := hp
  refine (famV_iff ν z t _).2 fun α x => ?_
  have e := ht (ν.eX (α - q.1.1.toAdd)) (ν.eX α) (by rw [← h₁, ← map_add, sub_add_cancel]) _ (pt ν x) z ν.J hJ
  have e₁ : uVal D F k (ν.eX (α - q.1.1.toAdd)) p.g.b (pt ν x) z ν.J = _ := h₂ ▸ uVal_eq ν z k _ q.1.2.b x
  have e₂ : pt ν x ≫ DegPre.trPt D F p.g.b = pt ν (x * q.1.2.b) := h₂ ▸ pt_tr ν x q.1.2.b
  have e₃ : (val (LB.mulGen D.P.L _ _ _ _ (p.g.s (ν.eX (α - q.1.1.toAdd))) w) (𝟙 (Sp F)) z ν.J).val =
      toStk z (q.1.2.s (α - q.1.1.toAdd)) * toStk z wv := by
    rw [h₃, hw, toStk_vF hJ, toStk_vF hJ]
    exact congrArg Units.val (val_mul hJ _ _ _)
  rw [e₁, e₂, pt_fst, ← H, Units.val_mul] at e
  refine Eq.trans ?_ e.symm
  erw [e₃]
  rw [NumD.phi, map_mul (toStk z), Units.val_mul, Units.val_mul, map_mul (toStk z), map_mul (toStk z)]
  change _ = _ * _ * (toStk z _ * _)
  ring
end GlobalTheory.Ex.FamVal
