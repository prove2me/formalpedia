-- Prove2me | Definitions.hex_56.hex_4c.Def_MarkovScatteringCharged_ChargedSpectrumClosure
-- name    : MarkovScatteringCharged_ChargedSpectrumClosure
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:54:21.846891+00:00
-- url     : https://prove2.me/theorems/564c5f63-f68e-5f9c-b07d-40c51115c23e
-- title:
--   Shared-site coefficient context · ChargedSpectrumClosure
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumClosure.lean

import Definitions.hex_14.hex_e5.Def_MarkovScatteringCharged_ChargedSpectrumPhysicalProbe
import Definitions.hex_71.hex_c1.Def_MarkovScatteringCharged_ChargedSpectrumPerturbation

/-! Closing the finite shared-site inverse problem. The same assignment of
sites suffices at all orders and for every new common finite regulator. -/
namespace MarkovScattering.ChargedSpectrum.Sites
noncomputable section
open Matrix Perturbation
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

def Frame.physicalRead (F : Frame P) (offset scale : ℝ) (a b c : A) : ℂ :=
  let s := commonPhysicalEnergy (F.mass offset scale) offset
  SpeciesTree.observe (F.speciesData offset scale (physicalProbeDatum s) (F.neutralPreparation b c)) Finset.univ 0 a

/-- A source stated in the same measured mode coordinates as the probes. -/
def Frame.siteSource (F : Frame P) {n : ℕ} (source : Fin n → B → A → ℂ) (i : Fin n) (x : B × A) : ℂ :=
  (F.synth *ᵥ source i x.1) x.2



end
end MarkovScattering.ChargedSpectrum.Sites


