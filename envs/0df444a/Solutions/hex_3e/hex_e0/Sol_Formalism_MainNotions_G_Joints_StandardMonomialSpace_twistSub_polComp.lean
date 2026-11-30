-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistSub_polComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:02.785518+00:00
-- url     : https://prove2.me/submissions/9ad49235-9719-4b5d-a9e9-4c5f789b3f31

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_59.hex_32.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_of_mem
import Theorems.hex_0b.hex_33.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_of_ne
import Theorems.hex_70.hex_ba.Thm_P2M_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial__ebf017a2b89c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R) :
    twistSub LL S j (polComp R n d A) = polComp (GLLaurent R n) n d (twistSub LL S j A) := by
  classical
  induction A using MvPolynomial.induction_on' with
  | monomial m a =>
    have hm : (monomial m a : MvPolynomial (ι × Fin n) R) ∈ Pol R n (fun i => multideg m i) := by
      unfold Pol
      rw [monomial_mem_restrictSupport]
      exact Or.inl fun i => rfl
    by_cases hd : d = fun i => multideg m i
    · rw [hd, polComp_of_mem R n _ _ hm, polComp_of_mem _ n _ _ (hom_twistSub_monomial' LL S j m a)]
    · rw [polComp_of_ne R n _ _ _ hm hd, polComp_of_ne _ n _ _ _ (hom_twistSub_monomial' LL S j m a) hd, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
