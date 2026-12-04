-- Prove2me | Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:34:38.869155+00:00
-- url     : https://prove2.me/theorems/61eec395-4f8b-5b07-9b4b-187e435dc28c
-- title:
--   Al Tie Eta
-- statement:
--   Definitions and structural lemmas for Al Tie Eta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieEta.lean

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
namespace Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def TwoOver (𝔭 : Ideal (𝓞 D.host.F)) : Prop :=
  ∃ P Q : Ideal (𝓞 D.host.E), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
    P.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = 𝔭 ∧ Q.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = 𝔭
def sigO : 𝓞 D.host.E ≃+* 𝓞 D.host.E := RingOfIntegers.mapRingEquiv (starRingAut : D.host.E ≃+* D.host.E)
def LocGlobIdem : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)),
    IdemNT (v.adicCompletion F ⊗[F] E) ↔
      ∃ P Q : Ideal (𝓞 E), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
        P.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ Q.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal
variable (X : HidaSetting D)
def EtaF : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 X.B.I.F), ((Formalism.L2.SG.LocVol.etaV (E := X.B.I.E) v : ℤ) : ℝ) =
    Formalism.HermitianLattices.Ext.L3.etaF D.host.E D.host.F (plEquiv X v).asIdeal
def maxEquiv : HeightOneSpectrum (𝓞 X.B.I.F) ≃ {𝔭 : Ideal (𝓞 D.host.F) // 𝔭.IsMaximal} where
  toFun v := ⟨(plEquiv X v).asIdeal, (plEquiv X v).isMaximal⟩
  invFun 𝔭 := (plEquiv X).symm ⟨𝔭.1, 𝔭.2.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField 𝔭.2 (NumberField.RingOfIntegers.not_isField D.host.F)⟩
  left_inv v := by
    show (plEquiv X).symm ⟨(plEquiv X v).asIdeal, _, _⟩ = v
    rw [Equiv.symm_apply_eq]
  right_inv 𝔭 := by
    apply Subtype.ext
    show ((plEquiv X) ((plEquiv X).symm _)).asIdeal = 𝔭.1
    rw [Equiv.apply_symm_apply]
end Formalism.L2.SG.Pf.AlTieEta


