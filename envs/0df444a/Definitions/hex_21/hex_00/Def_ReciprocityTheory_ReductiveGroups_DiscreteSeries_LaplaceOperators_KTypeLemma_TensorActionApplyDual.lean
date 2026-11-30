-- Prove2me | Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:38:09.240415+00:00
-- url     : https://prove2.me/theorems/2100c004-ec65-4ed2-83a4-ce2303b06b75
-- title:
--   Tensor Action Apply Dual
-- statement:
--   Definitions and structural lemmas for Tensor Action Apply Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean

import Definitions.hex_f3.hex_0a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_MemEigenTensorSpaceIff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Defs
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
def wordE (E : Fin n → Fin n → Module.End ℂ M) (w : List (Fin n × Fin n)) : Module.End ℂ M :=
  (w.map fun p => E p.1 p.2).prod
abbrev KS (V : Submodule ℂ M) := (List (Fin n × Fin n) × Fin n) →₀ V
def sT (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M) : KS (n := n) V →ₗ[ℂ] (Fin n → M) :=
  Finsupp.lsum ℂ fun p => (LinearMap.single ℂ (fun _ : Fin n => M) p.2) ∘ₗ (wordE E p.1) ∘ₗ V.subtype
def sθ {MM : Type*} [AddCommGroup MM] [Module ℂ MM] (V : Submodule ℂ M)
    (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM) (ℓ : V →ₗ[ℂ] ℂ) : KS (n := n) V →ₗ[ℂ] (Fin n → MM) :=
  Finsupp.lsum ℂ fun p => (LinearMap.single ℂ (fun _ : Fin n => MM) p.2) ∘ₗ ℓ.smulRight (wordE EM p.1 φ)
def sES (V : Submodule ℂ M) : Module.End ℂ (KS (n := n) V) :=
  Finsupp.lsum ℂ fun p => ∑ d : Fin n, Finsupp.lsingle ((p.2, d) :: p.1, d)
def adL (a b : Fin n) (p : Fin n × Fin n) : (Fin n × Fin n) →₀ ℂ :=
  (if b = p.1 then Finsupp.single (a, p.2) 1 else 0) - (if p.2 = a then Finsupp.single (p.1, b) 1 else 0)
def adLW (a b : Fin n) : List (Fin n × Fin n) → (List (Fin n × Fin n) →₀ ℂ)
  | [] => 0
  | p :: w => (adL a b p).mapDomain (· :: w) + (adLW a b w).mapDomain (p :: ·)
def sA (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M) (hV : IsKStableSub ε E V)
    (a b : Fin n) : Module.End ℂ (KS (n := n) V) :=
  Finsupp.lsum ℂ fun p =>
    (∑ w' ∈ (adLW a b p.1).support, adLW a b p.1 w' • Finsupp.lsingle (w', p.2)) +
    (if h : ε a = ε b then Finsupp.lsingle p ∘ₗ (E a b).restrict (fun v hv => hV a b h v hv) else 0) +
    (if p.2 = b then Finsupp.lsingle (p.1, a) else 0)
end Defs
section Basic
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
end Basic
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


