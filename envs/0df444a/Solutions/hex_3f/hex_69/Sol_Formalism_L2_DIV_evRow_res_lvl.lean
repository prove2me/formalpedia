-- Prove2me | solution 1 for Formalism.L2.DIV.evRow_res_lvl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:38:59.970619+00:00
-- url     : https://prove2.me/submissions/4d35a0fd-0eac-49ac-836c-ded0a8c89404

import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Definitions.hex_f0.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecPerFF
import Definitions.hex_8d.hex_c8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_EvRowSurjective
import Theorems.hex_16.hex_e1.Thm_Formalism_L2_DIV_evRow_res
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_74.hex_8f.Thm_Formalism_L2_Col_unipotentActionForms_good
import Theorems.hex_fd.hex_71.Thm_Formalism_L2_G_ServJoint_lvlE_lvlPr_V0E
import Theorems.hex_cb.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_basis
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.G.ServJoint
open scoped ComplexOrder
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (h : (mtildeKGSD W Ch sel mu).Ok) (Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs R.r → X.K)) (P : LevFam X.E X.K R.r Pr.vGs)
namespace Formalism.L2.DIV
theorem _root_.solution (hX : X.Ok) {v0 : InfinitePlace X.K} (h0 : IsConjAt v0)
    (hpos : ((MtildeKCSD W Ch sel mu h).H.map v0.embedding).PosDef) (hXg : ∀ χ ∈ Xg, IsAbsIrrChar χ)
    (x : Fin (V0C W Ch sel mu h Xg P).d → X.K) :
    (mtildeKGSD W Ch sel mu).res h (evRow W Ch sel mu h Xg P x).1 =
      (MtildeKCSD W Ch sel mu h).basis.equivFun.symm
        (((MtildeKCSD W Ch sel mu h).lvlE (g0Act W Ch sel mu h) P.grp P.chr).mulVec
          (((MtildeKCSD W Ch sel mu h).lvlPr (g0Act W Ch sel mu h) P.grp P.chr *
            (MtildeKCSD W Ch sel mu h).V0E (g0Act W Ch sel mu h) Xg P.grp P.chr).mulVec x)) := by
  rw [lvlE_lvlPr_V0E (MtildeKCSD W Ch sel mu h) (g0Act W Ch sel mu h) Xg P.grp P.chr h0 hpos (unipotentActionForms_good W Ch sel mu hX h) hXg x]
  exact evRow_res W Ch sel mu h Xg P x
end Formalism.L2.DIV
