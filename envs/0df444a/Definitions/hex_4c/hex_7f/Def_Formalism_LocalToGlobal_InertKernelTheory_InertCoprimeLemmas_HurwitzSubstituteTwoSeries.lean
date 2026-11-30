-- Prove2me | Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:20:38.090299+00:00
-- url     : https://prove2.me/theorems/4c7ff8cb-b5d6-4520-9b30-dc0fb170146a
-- title:
--   Hurwitz Substitute Two Series
-- statement:
--   Definitions and structural lemmas for Hurwitz Substitute Two Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HurwitzSubstituteTwoSeries.lean

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Theorems.hex_8e.hex_5e.Thm_Formalism_FG_witt_char_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
section Gen
variable {K : Type*} [Field K] {σ : Type*}
def fc (n : σ →₀ ℕ) : K := ∏ x ∈ n.support, ((n x).factorial : K)
def Hur (R : Subring K) (f : MvPowerSeries σ K) : Prop := ∀ n, fc n * coeff n f ∈ R
variable (R : Subring K)
end Gen
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
section E
variable {K : Type*} [Field K] (R : Subring K)
end E
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Logs
variable (p : ℕ) [Fact p.Prime]
instance charZero_fraction_field_witt : CharZero (K0 p) :=
  haveI : CharZero (WW p) := Formalism.FG.witt_char_zero p
  charZero_of_injective_algebraMap (IsFractionRing.injective (WW p) (K0 p))
def Wr : Subring (K0 p) := (algebraMap (WW p) (K0 p)).range
variable (K1 : Type) [Field K1] [Algebra (K0 p) K1] (R1 : Subring K1)
  (hW : ∀ x : WW p, algebraMap (K0 p) K1 (algebraMap (WW p) (K0 p) x) ∈ R1)
include hW
end Logs
section Exp
variable {p : ℕ} [Fact p.Prime]
end Exp
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Gen2
variable {K : Type*} [Field K] {σ : Type*} (R : Subring K)
end Gen2
section Simeq
variable {p : ℕ} [Fact p.Prime]
end Simeq
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Two
variable {K : Type*} [Field K] {τ : Type*} [Finite τ]
end Two
section Jets
variable {p : ℕ} [Fact p.Prime]
local notation "KK" => K0 p
end Jets
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Conj
variable {p : ℕ} [Fact p.Prime]
local notation "KK" => K0 p
end Conj
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Transfer
variable (p : ℕ) [Fact p.Prime] (K1 : Type) [Field K1] [Algebra (K0 p) K1]
end Transfer
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
end Formalism.L2.KerInert.Jet


