-- Prove2me | Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
-- name    : Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:55:52.300157+00:00
-- url     : https://prove2.me/theorems/190fa963-1d1d-5575-bbd8-7e29440c8090
-- title:
--   Pow Four Lt Ceil Threshold Prime
-- statement:
--   Definitions and structural lemmas for Pow Four Lt Ceil Threshold Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
section AtRecord
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
end AtRecord
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
section AtRecord
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
end AtRecord
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
section Family
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
end Family
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
section AtRecordC
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)
end AtRecordC
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
section AtRecord
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}
end AtRecord
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
section AtRecord
variable {D : D7} {L : SizeData₂ D}
def pe_parAt (L : SizeData₂ D) (K : G.Consts) (Cr C bo Cb Cord : ℝ) : Par where
  x := L.sc.x
  ε := L.sc.eps
  e₂ := D.R.e
  nA := D.R.n
  k := D.R.k
  N := (D.R.N D.R.m : ℝ)
  t := D.R.t
  p₀ := ⌈L.sc.p0 D.R.k⌉₊
  La := L.LaG
  rG := (Formalism.MainNotions.rG L.sc.eps : ℝ)
  Sc := L.Sc
  η := L.etaSz
  ρ := G.rhoB D K L.sc
  th := 1 / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))
  K₀ := (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A)
  d := D.host.d
  C := max C 0
  β := max Cb 0 * L.sc.x ^ (-2 : ℝ)
  Cord := Cord
  Y := L.sc.X' * (1 + Cr * G.rhoB D K L.sc)
  s₀ := (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)
  bo := bo
end AtRecord
section Family
variable {eps : ℝ} (Fm : FamP eps)
end Family
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss.Marg
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
section marg
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
open Classical in

def margC (φ : β → α) (T : α → Finset ℤ) : ℕ := ∏ t, (if ∃ i, φ i = t then 1 else (T t).card)
end marg
def phi (D : D7) (p : ℕ) (t0 : HH D) : Fin (addOrderOf (hP D p)) → HH D := fun i => t0 + (i : ℕ) • hP D p
end Formalism.L2.GlobalTheoryTheory.Loss.Marg
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
section AtRecordMean
variable {D : D7} {L : SizeData₂ D}
end AtRecordMean
section FamilyMean
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
end FamilyMean
end Formalism.L2.GlobalTheoryTheory.Loss
end
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
section AtRecord
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
end AtRecord
section Family
variable {eps : ℝ} (Fm : FamP eps)
end Family
section Conclusion5₂
open Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData
variable {eps : ℝ} (Fm : FamP eps)
end Conclusion5₂
end Formalism.L2.GlobalTheoryTheory.Loss
end


