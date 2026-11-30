-- Prove2me | Definitions.hex_3c.hex_bd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GalOCOkToOC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:29.644013+00:00
-- url     : https://prove2.me/theorems/3cbd3f94-dfcf-50fe-97af-f929b68a0447
-- title:
--   Gal OCOk To OC
-- statement:
--   Definitions and structural lemmas for Gal OCOk To OC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/GalOCOkToOC.lean

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Theorems.hex_52.hex_80.Thm_GroundTheory_PAdicHodge_IntermediateField_norm_coe
import Theorems.hex_89.hex_1b.Thm_GroundTheory_PAdicHodge_gal_smul_coe_of_mem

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
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l) in

def clToC : PadicAlgCl l →+* ℂ_[l] := algebraMap _ _
theorem norm_clToC (x : PadicAlgCl l) : ‖clToC l x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x
variable (l K) in

def okToOC : OK l K →+* OC l :=
  (((clToC l).comp K.val.toRingHom).comp (OK l K).subtype).codRestrict (normInteger ℂ_[l]) fun x =>
    mem_normInteger.2 ((norm_clToC _).trans_le (mem_normInteger.1 x.2))
theorem galOC_okToOC (σ : Gal(PadicAlgCl l/K)) (x : OK l K) : galOC σ (okToOC l K x) = okToOC l K x :=
  Subtype.ext (gal_smul_coe_of_mem σ x.1)
def PAlg.cToUg (A : PAlg l) : ℂ_[l] →+* A.Ug :=
  (Localization.awayLift ((algebraMap A.U A.Ug).comp A.oC) (l : OC l) (by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit (l : A.U))).comp
    ((IsPerfectoidField.awayEquiv (K := ℂ_[l]) l).symm : ℂ_[l] →+* Localization.Away (l : OC l))
namespace Model
abbrev P (M : Model l K) : PAlg l ⥤ Type := PX M.p (okToOC l K)
abbrev MH (M : Model l K) (n j : ℕ) : Type 1 := CrystallineSemistableComparison.MH M.P n j
def galMH (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n j : ℕ) : M.MH n j →ₛₗ[ACris.galCris σ] M.MH n j :=
  (galMor σ (pxTw M.p (okToOC l K) σ (galOC_okToOC σ)) n).pull j
def phiMH (M : Model l K) (n j : ℕ) : M.MH n j →ₛₗ[ACris.phi ℂ_[l] l] M.MH n j := (phiMor M.P n).pull j
def pullMH {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n j : ℕ) : N.MH n j →ₗ[Acris l] M.MH n j :=
  (pullMor (pxMap (okToOC l K) u hu) n).pull j
end Model
end CrystallineSemistableComparison


