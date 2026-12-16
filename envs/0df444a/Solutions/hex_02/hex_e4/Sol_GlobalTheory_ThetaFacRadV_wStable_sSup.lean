-- Prove2me | solution 1 for GlobalTheory.ThetaFacRadV.wStable_sSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:38.870476+00:00
-- url     : https://prove2.me/submissions/0ed5d87c-7bc9-4247-8acc-f496e88cf29e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_3c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatibleStatement
import Definitions.hex_e6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleCharacterTwistStatement
import Definitions.hex_40.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalNormIdentityStatement
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLiftEqualityStatement
import Definitions.hex_96.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleThetaEqualityStatement
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalLiftIdentityStatement
import Definitions.hex_cb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WStableSSup
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacRadV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThetaFacRadV
theorem _root_.solution {B : Base F E} {om : Rep σ Y W} {D : Submodule ℂ (Fn F n d)} {c : Set (Submodule ℂ (Fn F n d))}
    (hne : c.Nonempty) (hc : IsChain (· ≤ ·) c) (h : ∀ N ∈ c, GlobalTheory.ThetaFac.WStable B om D N) :
    GlobalTheory.ThetaFac.WStable B om D (sSup c) := by
  have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
  refine ⟨fun v g hg Φ hΦ => ?_, fun γ hγ Φ hΦ Φ₁ hΦ₁ hd => ?_, fun k hk Φ hΦ => ?_⟩
  · obtain ⟨N, hN, hΦN⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hΦ
    exact (Submodule.mem_sSup_of_directed hne hdir).2 ⟨N, hN, (h N hN).fin v g hg Φ hΦN⟩
  · obtain ⟨N, hN, hΦN⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hΦ
    exact (Submodule.mem_sSup_of_directed hne hdir).2 ⟨N, hN, (h N hN).lie γ hγ Φ hΦN Φ₁ hΦ₁ hd⟩
  · obtain ⟨N, hN, hΦN⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hΦ
    exact (Submodule.mem_sSup_of_directed hne hdir).2 ⟨N, hN, (h N hN).cpt k hk Φ hΦN⟩
end GlobalTheory.ThetaFacRadV
