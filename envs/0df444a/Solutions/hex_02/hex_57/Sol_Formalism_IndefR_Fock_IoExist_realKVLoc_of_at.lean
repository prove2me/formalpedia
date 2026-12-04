-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.realKVLoc_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:21:23.157096+00:00
-- url     : https://prove2.me/submissions/6532c2ba-29b5-4cc7-9b6e-1a31e4eec6bf

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (M : DSModel W S') (p : D.what₂.Tau → ℕ) (nV : ℕ) (αV : D.what₂.Tau → ℚ)
    (ap am : D.what₂.Tau → ℕ → ℕ)
    (h : ∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) nV (αV τ) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ))) :
    RealKVLoc W M p nV αV := by
  intro τ
  obtain ⟨hε, h1, h2, h3, h4, h5, h6, h7⟩ := h τ
  exact ⟨hε, h1, ap τ, am τ, h2, h3, h4, h5, h6, h7⟩
end Formalism.IndefR.Fock.IoExist
