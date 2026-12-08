-- Prove2me | solution 1 for Formalism.L2.Col.hd_fam_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:11.116047+00:00
-- url     : https://prove2.me/submissions/c866e254-4b13-4ff7-86e8-7264a170df70

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
import Theorems.hex_c8.hex_6e.Thm_Formalism_L2_Col_rlh_conjP_conjP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ST : Finset (Pl E)} {π : 𝓞 E} {T : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Pairwise fun i j : ST ⊕ ST => IsCoprime (hd_fam ST i) (hd_fam ST j) := by
  have hmax : ∀ i, (hd_fam ST i).IsMaximal := by
    rintro (P | P)
    · exact P.1.isMaximal
    · exact (conjPrime₂ P.1).isMaximal
  have hinj : ∀ i j, hd_fam ST i = hd_fam ST j → i = j := by
    rintro (P | P) (Q | Q) h
    · exact congrArg Sum.inl (Subtype.ext (HeightOneSpectrum.ext h))
    · exact absurd (HeightOneSpectrum.ext h : P.1 = conjPrime₂ Q.1) (hc Q P)
    · exact absurd (HeightOneSpectrum.ext h : conjPrime₂ P.1 = Q.1).symm (hc P Q)
    · have h1 : conjPrime₂ P.1 = conjPrime₂ Q.1 := HeightOneSpectrum.ext h
      have h2 : P.1 = Q.1 := by rw [← rlh_conjP_conjP P.1, h1, rlh_conjP_conjP]
      exact congrArg Sum.inr (Subtype.ext h2)
  intro i j hij
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne (hmax i) (hmax j) fun h => hij (hinj i j h)
end Formalism.L2.Col
