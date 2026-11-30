-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.arithOf_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:23:05.920836+00:00
-- url     : https://prove2.me/submissions/50ea1ae1-f12e-41ff-ad99-ea83345d0fd5

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
private theorem cftData_congr {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {N N' q q' d d' : ℕ} [NeZero N]
    (hN : N = N') (hq : q = q') (hd : d = d') (r : (ZMod N)ˣ →* Multiplicative (E0 × A))
    (r' : (ZMod N')ˣ →* Multiplicative (E0 × A))
    (h : ∀ (p : ℕ) (h1 : Nat.Coprime p N) (h2 : Nat.Coprime p N'),
      r (ZMod.unitOfCoprime p h1) = r' (ZMod.unitOfCoprime p h2)) : cftData q d r = cftData q' d' r' := by
  subst hN; subst hq; subst hd
  have hr : r = r' := by
    ext1 u
    have hu : u = ZMod.unitOfCoprime (u : ZMod N).val (ZMod.val_coe_unit_coprime u) := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    rw [hu]
    exact h _ _ _
  rw [hr]
variable {eps : ℝ} (Fm : FamP eps) (x : ℝ)
variable {x}
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
section AtRecord
variable {D : D7} (L : SizeData₂ D)
end AtRecord
section Family
variable {eps : ℝ} (Fm : FamP eps)
end Family
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
namespace Mod
variable (M : Mod Fm x)
end Mod
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
namespace Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
end Mod
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
namespace Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
end Mod
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ}
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
section WinParts
variable {D : D7} {L : SizeData₂ D}
end WinParts
section WinLarge
variable {D : D7} {L : SizeData₂ D}
end WinLarge
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions.Lnk
open Formalism.BasicNotions
section
variable {D : D7} {L : SizeData₂ D}
end
end Formalism.MainNotions.Lnk
end
noncomputable section
namespace Formalism.MainNotions
open Formalism.MainNotions.Lnk
end Formalism.MainNotions
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {φ φ' : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) (H' : Formalism.HC.HostRaw φ') (h : φ = φ') (hq : H.q = H'.q)
    (hd : H.d = H'.d) (hQ : H.QS = H'.QS) (ha : artNum H = artNum H') : HEq (arithOf H) (arithOf H') := by
  subst h
  have hN : H.condN = H'.condN := by
    show H.QS * H.q * H.d = H'.QS * H'.q * H'.d
    rw [hq, hd, hQ]
  haveI : NeZero H.condN :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero H.QS_pos.ne' H.hyp.1.ne_zero) H.hyp.2.1.ne_zero⟩
  apply heq_of_eq
  unfold arithOf
  refine cftData_congr hN hq hd _ _ (fun p h1 h2 => ?_)
  have h3 := congrFun ha p
  unfold artNum at h3
  rw [dif_pos h1, dif_pos h2, Prod.mk.injEq] at h3
  have h4 := Formalism.HC.Frame.A.val_injective _ h3.2
  show Multiplicative.ofAdd ((Multiplicative.toAdd (Formalism.LFunctionChainParameters.LHost.sgn2 (H.art _).1.2),
      Multiplicative.toAdd (Formalism.LFunctionChainParameters.LHost.sgn2 (H.art _).1.1)),
      φ.iotaInv (H.art _).2) =
    Multiplicative.ofAdd ((Multiplicative.toAdd (Formalism.LFunctionChainParameters.LHost.sgn2 (H'.art _).1.2),
      Multiplicative.toAdd (Formalism.LFunctionChainParameters.LHost.sgn2 (H'.art _).1.1)),
      φ.iotaInv (H'.art _).2)
  rw [h3.1, h4]
end Formalism.MainNotions.Lnk
