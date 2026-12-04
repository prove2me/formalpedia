-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:11:44.869052+00:00
-- url     : https://prove2.me/submissions/b97ddbed-a6a1-4cfd-afaa-8b2e58d9ed6f

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Theorems.hex_15.hex_21.Thm_Formalism_L2_KerInert_Loc_resV_coeff
import Theorems.hex_e9.hex_6d.Thm_Formalism_L2_KerInert_Loc_resV_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
namespace Formalism.L2.KerInert.Loc
section Res
variable {ι κ R : Type} [CommRing R]
private theorem resV_one_lemma [Finite ι] {f : κ → ι} (hf : Function.Injective f) :
    resV f (1 : MvPowerSeries ι R) = 1 := by
  classical
  ext n
  rw [resV_coeff, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases h : n = 0
  · rw [if_pos h, if_pos (by rw [h, Finsupp.mapDomain_zero])]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    apply Finsupp.mapDomain_injective hf
    rw [h', Finsupp.mapDomain_zero]
end Res
variable {p : ℕ} [Fact p.Prime]
end Formalism.L2.KerInert.Loc
namespace Formalism.L2.KerInert
open Formalism.L2.KerInert.Loc Formalism.L2.G.Pend
end Formalism.L2.KerInert
end
end

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution [Finite ι] {f : κ → ι} (hf : Function.Injective f) (a : MvPowerSeries ι R) (k : ℕ) :
    resV f (a ^ k) = resV f a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, resV_one_lemma hf]
  | succ k ih => rw [pow_succ, pow_succ, resV_mul hf, ih]
end Formalism.L2.KerInert.Loc
