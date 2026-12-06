-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.conv_mem_mtSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:05.275971+00:00
-- url     : https://prove2.me/submissions/77f06ace-3692-4b31-b945-70b9b0c908ef

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Theorems.hex_07.hex_2f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_rS_rT
import Theorems.hex_0e.hex_a9.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_sphericalVector_fixed_left
import Theorems.hex_81.hex_0f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_sphericalVector_fixed_right
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_d9.hex_45.Thm_Formalism_UG_Final_HeckeConvMem
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_8c.hex_31.Thm_GlobalTheory_LFun_SatCompare_heckeVec_conv
import Theorems.hex_f2.hex_1a.Thm_GlobalTheory_LFun_SatCompare_heckeVec_smul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution {c t : ℕ} : ∀ f' ∈ mtSub v c t, ∀ g' ∈ mtSub v c t,
    conv (KGL v (c + t)) f' g' ∈ mtSub v c t := by
  rintro f' ⟨f, a1, a2, a3, a4⟩ g' ⟨g, b1, b2, b3, b4⟩
  have hK : IsCommensurated (KGL v c) := Final.GLintComm K v c
  have hK' : IsCommensurated (KGL v (c + t)) := Final.GLintComm K v (c + t)
  refine ⟨conv (KGL v c) g f, Final.HeckeConvMem _ _ ℂ hK' _ a1 _ b1,
    Final.HeckeConvMem _ _ ℂ hK _ b2 _ a2, ?_, fun B hB => ?_⟩
  · rw [heckeVec_conv hK' a1 b1 (sphericalVector_fixed_left _ _), heckeVec_conv hK b2 a2 (sphericalVector_fixed_right _ _), b3,
      ← a3]
    have e1 : ∀ Ψ, heckeVec (rS v (c + t) c) (KGL v c) g
        (heckeVec (rT v (c + t) c) (KGL v (c + t)) f' Ψ) =
        heckeVec (rT v (c + t) c) (KGL v (c + t)) f' (heckeVec (rS v (c + t) c) (KGL v c) g Ψ) :=
      fun Ψ => map_heckeVec hK' a1 (heckeLin hK b2 (rS v (c + t) c))
        (fun z y => (map_heckeVec hK b2 (rT v (c + t) c z)
          (fun g y => (rS_rT g z y).symm) y).symm) Ψ
    rw [e1]
  · obtain ⟨l, l1, l2⟩ := a4 B hB
    obtain ⟨l', m1, m2⟩ := b4 B hB
    exact ⟨l * l', fun V _ _ ρ x hx => by
      rw [heckeVec_conv hK b2 a2 hx.2.1, l1 V ρ x hx, heckeVec_smul hK b2, m1 V ρ x hx, mul_smul],
      fun V _ _ ρ x hx => by
      rw [heckeVec_conv hK' a1 b1 hx.2.1, m2 V ρ x hx, heckeVec_smul hK' a1, l2 V ρ x hx,
        mul_comm, mul_smul]⟩
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
