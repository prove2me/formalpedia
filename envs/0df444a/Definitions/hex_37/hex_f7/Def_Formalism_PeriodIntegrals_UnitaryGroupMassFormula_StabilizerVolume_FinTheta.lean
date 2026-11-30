-- Prove2me | Definitions.hex_37.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FinTheta
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:24:38.458708+00:00
-- url     : https://prove2.me/theorems/37f73dcb-1f53-4816-a270-9ca20770dbaf
-- title:
--   Fin Theta
-- statement:
--   Definitions and structural lemmas for Fin Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FinTheta.lean

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.FiniteThetaCoordinates
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
section Coord
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
def crd (R : Type) [CommRing R] [Algebra F R] (y : R ⊗[F] E) (k : Fin d) : R :=
  (Algebra.TensorProduct.basis R b).repr y k
end Coord
section Bounds
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
end Bounds
section Places
variable (F : Type) [Field F] [NumberField F]
def piV (v : HeightOneSpectrum (𝓞 F)) : AF F →ₐ[F] Fv F v := (evalV F v).comp (sndA F)
def piW (w : InfinitePlace F) : AF F →ₐ[F] w.Completion :=
  (Pi.evalAlgHom F (fun w : InfinitePlace F => w.Completion) w).comp (fstA F)
end Places
section Finite
variable {F : Type} [Field F] [NumberField F]
end Finite
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Main
end PI.VolStabS.FiniteThetaCoordinates
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
end PI.VolStabS


