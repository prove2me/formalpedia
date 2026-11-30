-- Prove2me | Definitions.hex_f3.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_OneOfConstantCoeff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_OneOfConstantCoeff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:47.638913+00:00
-- url     : https://prove2.me/theorems/f38a7276-1ec6-5f3c-a3bc-dd385df4eaa9
-- title:
--   One Of Constant Coeff
-- statement:
--   Definitions and structural lemmas for One Of Constant Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/OneOfConstantCoeff.lean

import Definitions.hex_b1.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_AddPreservesExpCongruence
import Definitions.hex_08.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_PowMod
import Theorems.hex_86.hex_88.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_IntA_add
import Theorems.hex_6f.hex_20.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_IntA_mul
import Theorems.hex_52.hex_f3.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_IntA_one
import Theorems.hex_fc.hex_38.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_IntA_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
namespace PI.UnitaryGroupMassFormula.PadicGainBound
section Sub
variable {σ τ Kc : Type} [Field Kc] (Oc : Subring Kc)
def intSub : Subring (MvPowerSeries σ (MvPolynomial τ Kc)) where
  carrier := {F | IntA Oc F}
  mul_mem' := IntA_mul Oc
  one_mem' := IntA_one Oc
  add_mem' := IntA_add Oc
  zero_mem' := IntA_zero Oc
  neg_mem' := fun hF n m => by
    rw [map_neg, MvPolynomial.coeff_neg]; exact Oc.neg_mem (hF n m)
end Sub
section Low
variable {σ A : Type} [CommRing A]
def LowOrd (k : ℕ) (F : MvPowerSeries σ A) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < k → MvPowerSeries.coeff e F = 0
end Low
section Trunc
variable (Sh : Shape) {Kc : Type} [Field Kc]
end Trunc
section Trunc2
variable (Sh : Shape) {Kc : Type} [Field Kc]
def sT (p : ℕ) (v : Fin Sh.nV) (e : Fin (Sh.n' v)) (a : Fin Sh.r0) (b : Fin Sh.r1) (D : ℕ) : MvPowerSeries Sh.ZV Kc :=
  ∑ l ∈ range (D + 1), MvPowerSeries.C ((-1 : Kc) ^ l) *
    MvPowerSeries.X (⟨v, (FormalGroupSystem.posSub e (2 * l), a, b)⟩ : Sh.ZV) ^ (p ^ (2 * l))
def sig (p : ℕ) (TT : ∀ v, Finset (Fin (Sh.n' v))) (v : Fin Sh.nV) (e : Fin (Sh.n' v)) (a : Fin Sh.r0) (b : Fin Sh.r1)
    (D : ℕ) : MvPowerSeries (AV Sh) (MvPolynomial Sh.FrV Kc) :=
  ∑ l ∈ range (D + 1), MvPowerSeries.C (MvPolynomial.C ((-1 : Kc) ^ l)) *
    subV Sh Kc TT ⟨v, (FormalGroupSystem.posSub e (2 * l), a, b)⟩ ^ (p ^ (2 * l))
end Trunc2
section AgreeSum
variable {σ A : Type} [CommRing A]
end AgreeSum
end PI.UnitaryGroupMassFormula.PadicGainBound


