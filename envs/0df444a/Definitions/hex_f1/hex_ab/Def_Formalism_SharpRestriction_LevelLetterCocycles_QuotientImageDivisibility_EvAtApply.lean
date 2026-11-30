-- Prove2me | Definitions.hex_f1.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvAtApply
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvAtApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:30.971012+00:00
-- url     : https://prove2.me/theorems/f1abde9f-6cc0-5822-ad1b-e55f633d4716
-- title:
--   Ev At Apply
-- statement:
--   Definitions and structural lemmas for Ev At Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/EvAtApply.lean

import Mathlib
import Definitions.hex_e9.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvROnePow
import Theorems.hex_0e.hex_3b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_LB_root_Zp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
section Con
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR} (W : LocWach PD LL O v n)
    [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [hpF : Fact PD.p.Prime]
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (F : Type) [Field F] [Algebra O F]
theorem rs_root (s : ℕ) (ζ : Rs F PD.p s) :
    Polynomial.aeval ((ζ : F) - 1) (Zp (O := O) PD.p (s + 1)) = 0 :=
  root_Zp PD.p (s + 1) (by rw [add_sub_cancel]; exact rs_pow_N F PD.p s ζ)
def evAt (a : ZMod n) (s : ℕ) (ζ : Rs F PD.p s) : LetA O n →+* F :=
  (evR PD.p (s + 1) hlm (rs_root F s ζ)).toRingHom.comp
    (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) a)
end Con
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB


