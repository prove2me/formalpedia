-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.crd_PqTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:25:53.640678+00:00
-- url     : https://prove2.me/submissions/87a63db3-bf2a-4fb9-b83f-132c64d15180

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_66.hex_e3.Thm_Formalism_MainNotions_LatticeVariant_crd_poly
import Theorems.hex_83.hex_b7.Thm_Formalism_MainNotions_LatticeVariant_PqTw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution {P : PlE D.host} (hP : IsSplitPl D.host P ∧ P ∉ X.S0 i) (Q : Finset (PlE D.host)) (M : ℕ)
    (γ : DelQM D.host (X.l i) Q M) {w : Y.Fm i j b ⊗[X.O i] LamO X i Q M}
    (h : IntIn p.B (LamO X i Q M) w) :
    IntIn p.B (LamO X i Q M) (PqTw Y i j b Q M P γ w) ∧
      crd β (LamO X i Q M) (PqTw Y i j b Q M P γ w) =
        (p.Pm β (LamO X i Q M) P (grp i Q M γ)).mulVec (crd β (LamO X i Q M) w) := by
  rw [PqTw_eq p hP]
  exact crd_poly β (Finset.Icc 1 D.R.r) (ck X i P) (p.Tk P) (p.Tk_stable P) (fun k => grp i Q M γ ^ k) h
end Pack
end Formalism.MainNotions.LatticeVariant
