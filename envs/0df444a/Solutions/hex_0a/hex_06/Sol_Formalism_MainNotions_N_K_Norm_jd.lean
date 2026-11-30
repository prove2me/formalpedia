-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.jd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:58.471047+00:00
-- url     : https://prove2.me/submissions/42aa66d1-eb0a-4f69-a8c3-70d4baa85e2b

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_62.hex_0a.Thm_Formalism_MainNotions_N_K_Norm_exists_equiv_of_conj
import Theorems.hex_1b.hex_1f.Thm_Formalism_MainNotions_N_K_Norm_isCrys_congr
import Theorems.hex_0c.hex_8b.Thm_Formalism_MainNotions_N_K_Norm_isJumpV_congr
import Theorems.hex_a0.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_multV_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL] {k : ℕ}
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution {N N' : G →* Matrix (Fin k) (Fin k) LL} (h : IsConjM ⇑N ⇑N') :
    (IsCrys PD (matRep N) → IsCrys PD (matRep N')) ∧
    (∀ τ a, multV PD (matRep N) τ a = multV PD (matRep N') τ a) ∧
    (∀ τ a, IsJumpV PD (matRep N) τ a ↔ IsJumpV PD (matRep N') τ a) := by
  obtain ⟨e, he⟩ := exists_equiv_of_conj h
  exact ⟨isCrys_congr PD e he, multV_congr PD e he, isJumpV_congr PD e he⟩
end Formalism.MainNotions.N.K.Norm
