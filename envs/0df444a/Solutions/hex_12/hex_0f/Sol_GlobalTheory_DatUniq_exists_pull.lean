-- Prove2me | solution 1 for GlobalTheory.DatUniq.exists_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:32.53537+00:00
-- url     : https://prove2.me/submissions/6653f6bd-9d43-4de1-b376-7908338799d7

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDegenerationDataAlgebraicPointModel
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCompleteNormalSubringJoin
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordOfIsPullDegId
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_98.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DegenerationDataCoordsNeZeroLatticesIsomorphic
import Theorems.hex_85.hex_d1.Thm_GlobalTheory_DatUniq_isOpen_locus
import Theorems.hex_33.hex_58.Thm_GlobalTheory_DatUniq_ker_mem
import Theorems.hex_44.hex_43.Thm_GlobalTheory_DatUniq_locus_eq
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_15.hex_f0.Thm_GlobalTheory_DatUniq_vPsiAt_eq
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_LN_exists_polAV_of_polAt
import Theorems.hex_66.hex_54.Thm_GlobalTheory_PelCoordPull_exists_pelUnif_psiCoord
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DatUniq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
theorem solution (A : DatAt Y P) (S : Subring ↥C.S) [IsLocalRing S] (hN : IsNoetherianRing S)
    (hI : IsIntegrallyClosed S) (hc : IsAdicComplete (maximalIdeal S) S) (h1 : ∀ z : S, ‖(z : ↥C.S)‖ ≤ 1)
    (hm : ∀ z : S, z ∈ maximalIdeal S ↔ ‖(z : ↥C.S)‖ < 1) (φ : A.R →+* S)
    (hφ : S.subtype.comp φ = (intO ↥C.S).subtype.comp A.f) (t : SAB H (Sp S)) (m : SABMap t A.t (spMap φ))
    (hp : GlobalTheory.LN.PolAt t (jK S)) :
    ∃ (U : PELUnif (maximalIdeal S) t) (e : A.Ylat ≃ₗ[𝓞 E] U.D.toPre.X),
      ∀ χ, vPsiAt U.D.toPre S.subtype p (e χ) = vPsiAt A.U.D.toPre ((intO ↥C.S).subtype.comp A.f) p χ := by
  obtain ⟨L₁, L₂, -⟩ := GlobalTheory.firstFiveLaws
  obtain ⟨B, -, gen, hg, hw, -⟩ := GlobalTheory.LN.exists_polAV_of_polAt L₁ L₂ E H S t hp
  have hφ' : ∀ a, ((φ a : S) : ↥C.S) = ((A.f a : intO ↥C.S) : ↥C.S) := fun a => RingHom.congr_fun hφ a
  obtain ⟨U, e, he⟩ := GlobalTheory.PelCoordPull.exists_pelUnif_psiCoord E H A.R S φ A.t t m A.U _ A.noeth A.normal A.complete
    hN hI hc (fun a ha => (hm _).2 (hφ' a ▸ A.f_loc a ha)) (isOpen_locus A) (locus_eq A).le A.unitOn
    (ker_mem A _ (by rw [← hφ, RingHom.ker_comp_of_injective φ S.subtype_injective])) ⟨B, gen, hg, hw⟩
  refine ⟨U, e, fun χ => ?_⟩
  obtain ⟨r, hr, -⟩ := (GlobalTheory.PsiCoordLocal.main A.R A.U.D A.normal χ).1
  obtain ⟨u, hu⟩ := he χ r hr
  rw [vPsiAt_eq hI U.D S.subtype h1 p hu, vPsiAt_eq A.normal A.U.D _ (fun a => (A.f a).2) p hr, map_mul, norm_mul,
    norm_unit S.subtype h1, one_mul, ← hφ]
  rfl
