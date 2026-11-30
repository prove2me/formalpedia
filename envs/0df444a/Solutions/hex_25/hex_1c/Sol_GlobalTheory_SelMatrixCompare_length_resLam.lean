-- Prove2me | solution 1 for GlobalTheory.SelMatrixCompare.length_resLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:55:12.400957+00:00
-- url     : https://prove2.me/submissions/94f15de3-f44d-496e-96ce-b548cc77107b

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Theorems.hex_2a.hex_da.Thm_GlobalTheory_SelMatrixCompare_maxLam_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
open GlobalTheory GlobalTheory.SelMatrixCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.SelMatrixCompare
theorem _root_.solution (i : X.Tw) (M : ℕ) (ι : Type) [Fintype ι] :
    Module.length (abelian₂ X i M ι) (ResLam X i M ι) = 1 := by
  have : IsSimpleModule (abelian₂ X i M ι) (abelian₂ X i M ι ⧸ maxLam X i M ι) :=
    isSimpleModule_iff_isCoatom.2 (maxLam_isMaximal X i M ι).out
  exact Module.length_eq_one (abelian₂ X i M ι) (abelian₂ X i M ι ⧸ maxLam X i M ι)
end GlobalTheory.SelMatrixCompare
