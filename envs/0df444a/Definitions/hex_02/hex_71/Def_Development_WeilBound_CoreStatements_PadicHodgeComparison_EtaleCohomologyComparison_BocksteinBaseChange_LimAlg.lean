-- Prove2me | Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:38:58.854646+00:00
-- url     : https://prove2.me/theorems/0271f9d8-0cb3-5e17-acc6-b41e99503670
-- title:
--   Lim Alg
-- statement:
--   Definitions and structural lemmas for Lim Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimAlg.lean

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ThetaSetupAlgebraMaps
import Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsFirstChernClassOfLineBundle
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
def limMod {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g)) :
    GMod R Γ where
  N j := (S j).lim
  act j g := (act j g).lim.toAddMonoidHom
def limAlg {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g))
    (one : ∀ n, (S 0).M n) (cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n) : GAlg R Γ where
  toGMod := limMod S act
  one x := ∀ n, (show (S 0).lim from x).1 n = one n
  cup {i j} x y z := ∀ n, (show (S (i + j)).lim from z).1 n = cup n i j ((show (S i).lim from x).1 n) ((show (S j).lim from y).1 n)
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace Model
abbrev MS (M : Model l K) (j : ℕ) : Sys.{1} (Acris l) := MSys M.P j
def galS (M : Model l K) (j : ℕ) (σ : Gal(PadicAlgCl l/K)) : Sys.Hom (M.MS j) (M.MS j) (ACris.galCris σ) where
  f n := M.galMH σ n j
  comm n x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => (PAlg.pdOk_twId σ _).red_acr n.le_succ _))
def phiS (M : Model l K) (j : ℕ) : Sys.Hom (M.MS j) (M.MS j) (ACris.phi ℂ_[l] l) where
  f n := M.phiMH n j
  comm n x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => (PAlg.pdOk_frob _).red_acr n.le_succ _))
def pullS {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (j : ℕ) : Sys.Hom (N.MS j) (M.MS j) (RingHom.id _) where
  f n := pullMH u hu n j
  comm n x := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
def MA (M : Model l K) : GAlg (Acris l) K.fixingSubgroup :=
  limAlg M.MS (σ := fun g => ACris.galCris (IntermediateField.fixingSubgroupEquiv K g))
    (fun j g => M.galS j (IntermediateField.fixingSubgroupEquiv K g)) (fun n => CH.oneH (AcrEl M.P n))
    (fun n _ _ x y => (CH.mulP (AcrEl M.P n)).cup rfl x y)
end Model
end CrystallineSemistableComparison


