-- Prove2me | solution 1 for Formalism.L2.Col.Primes.PiGCong.g_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:12.632236+00:00
-- url     : https://prove2.me/submissions/8a2a21f7-699c-4a22-a904-bd379bac5a99

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d2.hex_38.Def_Formalism_LocalToGlobal_UnitaryNorms_RealCyclotomicTwoPower
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Theorems.hex_ab.hex_78.Thm_Formalism_L2_Col_Primes_natCast_dvd_intCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
attribute [instance] Fields.fieldF Fields.nfF Fields.fieldE Fields.nfE Fields.fieldK Fields.nfK Fields.algFE
  Fields.starE Fields.starK Fields.ftTau Fields.deTau
attribute [instance] Primes.ftWord Primes.deWord
open Formalism.L2.Col.Primes
variable {X : Fields} (Pr : Primes X)
variable {Pr}
namespace Formalism.L2.Col.Primes
namespace PiGCong
theorem _root_.solution (h : Pr.PiGCong) (hn : ∀ i, Pr.piG i * X.conjO (Pr.piG i) = (Pr.g i : 𝓞 X.E)) (i : Fin 2) :
    Pr.g i ≡ 1 [MOD Pr.cond] := by
  have hx := h i
  have hc : ((Pr.cond : ℕ) : 𝓞 X.E) ∣ X.conjO (Pr.piG i) - 1 := by
    have := map_dvd X.conjO hx
    rwa [map_sub, map_one, map_natCast] at this
  have hg : ((Pr.cond : ℕ) : 𝓞 X.E) ∣ (((Pr.g i : ℤ) - 1 : ℤ) : 𝓞 X.E) := by
    have he : (((Pr.g i : ℤ) - 1 : ℤ) : 𝓞 X.E)
        = (Pr.piG i - 1) * X.conjO (Pr.piG i) + (X.conjO (Pr.piG i) - 1) := by
      push_cast
      rw [← hn i]
      ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hx _) hc
  exact (Nat.modEq_iff_dvd.2 (natCast_dvd_intCast hg)).symm
end PiGCong
end Formalism.L2.Col.Primes
