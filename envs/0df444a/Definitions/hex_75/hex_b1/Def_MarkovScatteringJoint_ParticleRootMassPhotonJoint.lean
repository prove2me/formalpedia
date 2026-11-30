-- Prove2me | Definitions.hex_75.hex_b1.Def_MarkovScatteringJoint_ParticleRootMassPhotonJoint
-- name    : MarkovScatteringJoint_ParticleRootMassPhotonJoint
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:21:44.281842+00:00
-- url     : https://prove2.me/theorems/75b1b34a-881d-5d4e-b618-6ee928034b27
-- title:
--   Joint Maxwell readout for the measured electron line
-- statement:
--   Defines the signed energy transfer for an incoming or outgoing Maxwell photon and the earlier/later joint measurement divided by the gains.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleRootMassPhotonJoint.lean#L17-L31

import Definitions.hex_67.hex_e3.Def_MarkovScatteringJoint_NativeSupport_15
import Definitions.hex_4c.hex_74.Def_MarkovScatteringJoint_NativeSupport_18
import Definitions.hex_a3.hex_21.Def_MarkovScatteringJoint_NativeSupport_19
import Definitions.hex_cd.hex_0d.Def_MarkovScatteringJoint_NativeSupport_20

namespace MarkovScattering.ParticleRootMass

open scoped BigOperators Matrix Topology
open Filter ParticleDiracLine
open ParticlePhoton (bitSign maxwellRho maxwellSpatial)
open ParticlePhoton.Limit (latticeMode amputate latticeSource finiteSpatialResponse_tendsto_orders)

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The sign specifies an incoming or outgoing external photon. The
Maxwell frequency, and hence its temporal Markov gain, is unsigned. The
spatial vector is already oriented as the transferred momentum. -/
def photonTransferEnergy (incoming : Bool) (k : Fin 3 → ℝ) : ℝ :=
  if incoming then maxwellSpatial 0 k else -maxwellSpatial 0 k

/-- Joint earlier/later photon readout, with the measured photon factors divided out. -/
def maxwellJointReading (δ : ℝ) (k : J → Fin 3 → ℝ) (D : Finset J → SpinMatrix)
    (V : J → SpinMatrix) (u v : Spinor) : ℂ :=
  let ρ := fun j => maxwellRho δ (maxwellSpatial 0 (k j))
  (∑ x : J → (J → Bool × Bool), (externalLaw (resolvedBitLaw ρ) x : ℂ) *
    ((∏ i, (bitSign (x i i).1 : ℂ)) *
      externalLineReading D V u v (fun j => ∑ i, (bitSign (x i j).2 : ℂ)))) /
    (∏ i, (ρ i : ℂ))







end
end MarkovScattering.ParticleRootMass


