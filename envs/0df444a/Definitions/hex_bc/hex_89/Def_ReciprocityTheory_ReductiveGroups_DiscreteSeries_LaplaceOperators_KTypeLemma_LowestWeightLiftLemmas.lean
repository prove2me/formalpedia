-- Prove2me | Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:30.878394+00:00
-- url     : https://prove2.me/theorems/bc890fed-5774-5d63-91da-12b24f25a823
-- title:
--   Lowest Weight Lift Lemmas
-- statement:
--   Definitions and structural lemmas for Lowest Weight Lift Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
def wOp (E : Fin n → Fin n → Module.End ℂ M) : (List (Fin n × Fin n) →₀ ℂ) →ₗ[ℂ] Module.End ℂ M :=
  Finsupp.linearCombination ℂ (wordE E)
def lOp (E : Fin n → Fin n → Module.End ℂ M) : (Fin n × Fin n →₀ ℂ) →ₗ[ℂ] Module.End ℂ M :=
  Finsupp.linearCombination ℂ (fun q => E q.1 q.2)
section Lift
variable (V : Submodule ℂ M)
def Bc (c : Fin n) (v : V) : (List (Fin n × Fin n) →₀ ℂ) →ₗ[ℂ] KS (n := n) V :=
  Finsupp.linearCombination ℂ (fun w' => Finsupp.single (w', c) v)
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (hV : IsKStableSub ε E V)
def tL (a b : Fin n) : (Fin n × Fin n →₀ ℂ) →ₗ[ℂ] (Fin n × Fin n →₀ ℂ) :=
  Finsupp.linearCombination ℂ (adL a b)
def TW (a b : Fin n) : (List (Fin n × Fin n) →₀ ℂ) →ₗ[ℂ] (List (Fin n × Fin n) →₀ ℂ) :=
  Finsupp.linearCombination ℂ (adLW a b)
def kap : (Fin n × Fin n →₀ ℂ) →ₗ[ℂ] (List (Fin n × Fin n) →₀ ℂ) →ₗ[ℂ] (List (Fin n × Fin n) →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun p => Finsupp.lmapDomain ℂ ℂ (p :: ·))
def Dm (a b : Fin n) : Module.End ℂ (KS (n := n) V) :=
  Finsupp.lsum ℂ fun p =>
    ∑ w' ∈ (adLW a b p.1).support, adLW a b p.1 w' • Finsupp.lsingle (R := ℂ) (M := V) (w', p.2)
def eV (a b : Fin n) : Module.End ℂ V :=
  if h : ε a = ε b then (E a b).restrict (fun v hv => hV a b h v hv) else 0
def Fm (a b : Fin n) : Module.End ℂ (KS (n := n) V) :=
  Finsupp.lsum ℂ fun p => Finsupp.lsingle p ∘ₗ eV V ε E hV a b
def Gm (a b : Fin n) : Module.End ℂ (KS (n := n) V) :=
  Finsupp.lsum ℂ fun p => if p.2 = b then Finsupp.lsingle (R := ℂ) (M := V) (p.1, a) else 0
end Lift
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas


