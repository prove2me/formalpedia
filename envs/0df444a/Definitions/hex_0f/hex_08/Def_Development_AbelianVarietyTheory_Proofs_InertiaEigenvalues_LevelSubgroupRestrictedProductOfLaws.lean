-- Prove2me | Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T14:00:07.675718+00:00
-- url     : https://prove2.me/theorems/0f085b47-7db6-5ffb-88e2-fe133d7bd656
-- title:
--   Level Subgroup Restricted Product Of Laws
-- statement:
--   Definitions and structural lemmas for Level Subgroup Restricted Product Of Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelSubgroupRestrictedProductOfLaws.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_2c.Thm_Formalism_L2_DIV_idemAd_neg
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_a0.hex_22.Thm_GlobalTheory_IdemSupport_piece_mem
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Generic
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
theorem piece_one {e : A} (he : e * e = e) : piece he (1 : GL n A) = 1 :=
  Units.ext (mix_self e _)
theorem piece_mul' {e : A} (he : e * e = e) (x y : GL n A) : piece he (x * y) = piece he x * piece he y :=
  Units.ext (by
    show e • (x.1 * y.1) + (1 - e) • (1 : Matrix n n A) = (e • x.1 + (1 - e) • 1) * (e • y.1 + (1 - e) • 1)
    rw [mix_mul he, Matrix.one_mul])
end Generic
section Stab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Stab
section Adelic
variable {D : D7}
def phi (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : Formalism.L2.Herm.intAf D.host.F D.host.E :=
  adS D.host.F D.host.E (idemAd fun w => w = v)
theorem phi_idem (v : HeightOneSpectrum (𝓞 D.host.F)) : phi D v * phi D v = phi D v := by
  unfold phi
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  refine FiniteAdeleRing.ext _ fun w => ?_
  by_cases h : w = v
  · have e := idemAd_pos (F := D.host.F) (P := fun w => w = v) (v := w) h
    exact (congrArg₂ (· * ·) e e).trans ((one_mul _).trans e.symm)
  · have e := idemAd_neg (F := D.host.F) (P := fun w => w = v) (v := w) h
    exact (congrArg₂ (· * ·) e e).trans ((zero_mul _).trans e.symm)
theorem phi_idem' (v : HeightOneSpectrum (𝓞 D.host.F)) :
    (phi D v : Formalism.IndefR.Lev.EAf D) * (phi D v : Formalism.IndefR.Lev.EAf D) = (phi D v : Formalism.IndefR.Lev.EAf D) :=
  congrArg Subtype.val (phi_idem v)
def epsF (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : AF D.host.F := (exists_placeIdem (D := D) v).choose
theorem epsF_spec (v : HeightOneSpectrum (𝓞 D.host.F)) : IsPlaceIdem D v (epsF D v) :=
  (exists_placeIdem (D := D) v).choose_spec
def fE (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : AE D := algebraMap _ _ (epsF D v)
theorem fE_idem (v : HeightOneSpectrum (𝓞 D.host.F)) : fE D v * fE D v = fE D v := by
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  exact place_idem hΦ (epsF_spec v)
theorem fE_conj (v : HeightOneSpectrum (𝓞 D.host.F)) : cA D (fE D v) = fE D v := cA_algebraMap _
def cmp (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) : GA D V →* GA D V where
  toFun g := ⟨piece (fE_idem v) g.1, piece_mem _ _ (fE_idem v) (fE_conj v) g.2⟩
  map_one' := Subtype.ext (piece_one (fE_idem v))
  map_mul' x y := Subtype.ext (piece_mul' (fE_idem v) x.1 y.1)
variable (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V)
end Adelic
section Local
variable {D : D7} {ι : Formalism.L2.DIV.AfE D.host.F D.host.E →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E}
def badPl (ι : Formalism.L2.DIV.AfE D.host.F D.host.E →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E)
    (a : Formalism.IndefR.Lev.EAf D) : Set (HeightOneSpectrum (𝓞 D.host.F)) :=
  (fun Q : HeightOneSpectrum (𝓞 D.host.E) => Q.under (𝓞 D.host.F)) ''
    {Q | ι a Q ∉ Q.adicCompletionIntegers D.host.E}
variable (hι : ∀ x a, ι (x ⊗ₜ[D.host.F] a) = algebraMap D.host.E _ x * GlobalTheory.AdeleBaseChange.adMap D.host.F D.host.E a)
include hι
end Local
section Level
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
end Level
end GlobalTheory.LevelProduct
end


