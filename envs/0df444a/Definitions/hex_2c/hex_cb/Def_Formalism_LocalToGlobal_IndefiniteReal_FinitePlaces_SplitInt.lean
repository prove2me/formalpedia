-- Prove2me | Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:39.116753+00:00
-- url     : https://prove2.me/theorems/2ccb9c7b-a3b8-5628-b0a8-afbfada38300
-- title:
--   Split Int
-- statement:
--   Definitions and structural lemmas for Split Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitInt.lean

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_b9.Thm_Formalism_IndefR_Fin_algebraMap_O
import Theorems.hex_ef.hex_d6.Thm_Formalism_IndefR_Fin_val_coe_lt_one_iff
import Theorems.hex_64.hex_72.Thm_Formalism_IndefR_Fin_val_emb_le
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
def valIdeal {w : HeightOneSpectrum (𝓞 D.host.F)} (ι : D.host.E →ₐ[D.host.F] w.adicCompletion D.host.F) :
    Ideal (𝓞 D.host.E) where
  carrier := {x | Valued.v (ι (x : D.host.E)) < 1}
  add_mem' := fun {x y} hx hy => by
    show Valued.v (ι ((x + y : 𝓞 D.host.E) : D.host.E)) < 1
    rw [show ((x + y : 𝓞 D.host.E) : D.host.E) = (x : D.host.E) + (y : D.host.E) from rfl, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  zero_mem' := by
    show Valued.v (ι ((0 : 𝓞 D.host.E) : D.host.E)) < 1
    rw [show ((0 : 𝓞 D.host.E) : D.host.E) = 0 from rfl, map_zero, Valuation.map_zero]; exact zero_lt_one
  smul_mem' := fun c {x} hx => by
    show Valued.v (ι ((c • x : 𝓞 D.host.E) : D.host.E)) < 1
    rw [show ((c • x : 𝓞 D.host.E) : D.host.E) = (c : D.host.E) * (x : D.host.E) from rfl, map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (val_emb_le w ι c)) hx
theorem valIdeal_prime {w : HeightOneSpectrum (𝓞 D.host.F)} (ι : D.host.E →ₐ[D.host.F] w.adicCompletion D.host.F) :
    (valIdeal ι).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : 𝓞 D.host.E) ∈ valIdeal ι := h ▸ Submodule.mem_top
    change Valued.v (ι ((1 : 𝓞 D.host.E) : D.host.E)) < 1 at h1
    rw [show ((1 : 𝓞 D.host.E) : D.host.E) = 1 from rfl, map_one, Valuation.map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := by
    intro x y hxy
    change Valued.v (ι ((x * y : 𝓞 D.host.E) : D.host.E)) < 1 at hxy
    rw [show ((x * y : 𝓞 D.host.E) : D.host.E) = (x : D.host.E) * (y : D.host.E) from rfl, map_mul,
      Valuation.map_mul] at hxy
    by_contra hc
    push Not at hc
    obtain ⟨hx, hy⟩ := hc
    change ¬ Valued.v (ι (x : D.host.E)) < 1 at hx
    change ¬ Valued.v (ι (y : D.host.E)) < 1 at hy
    push Not at hx hy
    exact absurd hxy (not_lt.2 (one_le_mul hx hy))
theorem algebraMap_mem_valIdeal {w : HeightOneSpectrum (𝓞 D.host.F)}
    (ι : D.host.E →ₐ[D.host.F] w.adicCompletion D.host.F) {f : 𝓞 D.host.F} (hf : f ∈ w.asIdeal) :
    algebraMap (𝓞 D.host.F) (𝓞 D.host.E) f ∈ valIdeal ι := by
  change Valued.v (ι ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) f : 𝓞 D.host.E) : D.host.E)) < 1
  rw [algebraMap_O, AlgHom.commutes]
  exact (val_coe_lt_one_iff w f).2 hf
def plOf {w : HeightOneSpectrum (𝓞 D.host.F)} (ι : D.host.E →ₐ[D.host.F] w.adicCompletion D.host.F) :
    HeightOneSpectrum (𝓞 D.host.E) where
  asIdeal := valIdeal ι
  isPrime := valIdeal_prime ι
  ne_bot := by
    obtain ⟨n, hnw, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    intro h
    have := algebraMap_mem_valIdeal ι hnw
    rw [h, Ideal.mem_bot, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)] at this
    exact hn0 this
end Formalism.IndefR.Fin
end


