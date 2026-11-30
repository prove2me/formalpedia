-- Prove2me | solution 1 for Formalism.L2.G.Model.psiL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:53:28.736085+00:00
-- url     : https://prove2.me/submissions/a4a6c30e-e8b8-479d-b33f-04b1f21d8abc

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [IsDomain R'] [Field K']
  [Algebra R' K'] (φ : R →+* R') (φK : K →+* K')
  (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
namespace Formalism.L2.G.Model
theorem _root_.solution (R K : Type) [CommRing R] [Field K] [Algebra R K] (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R) :
    psiL R K m lam g f =
      g.det ^ (-(lam (Fin.last m))) • rowAct K g⁻¹ (MvPolynomial.map (algebraMap R K) f) := rfl
end Formalism.L2.G.Model
