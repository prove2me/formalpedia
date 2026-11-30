-- Prove2me | Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
-- name    : GroundTheory_AutomorphicForms_LeviStagesExact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:19:54.533919+00:00
-- url     : https://prove2.me/theorems/77decc79-2c49-5fd0-8951-97ec2ced689c
-- title:
--   Levi Stages Exact
-- statement:
--   Definitions and structural lemmas for Levi Stages Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesExact.lean

import Mathlib
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b0.hex_2d.Thm_GroundTheory_Automorphic_Parabolic_isClosed_levi
import Theorems.hex_8b.hex_60.Thm_GroundTheory_Automorphic_Parabolic_isClosed_unipotentRadical
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Automorphic
namespace Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ}
section Compact
theorem isClosed_leviUnipotent :
    IsClosed ((leviUnipotent F n β γ : Subgroup (levi F n β)) : Set (levi F n β)) := by
  rw [leviUnipotent, Subgroup.coe_subgroupOf]
  exact isClosed_unipotentRadical.preimage continuous_subtype_val
theorem isClosedEmbedding_leviUnipotent :
    IsClosedEmbedding fun u : leviUnipotent F n β γ => ((u : levi F n β) : GL (Fin n) F) :=
  isClosed_levi.isClosedEmbedding_subtypeVal.comp
    isClosed_leviUnipotent.isClosedEmbedding_subtypeVal
instance locallyCompactSpace_leviUnipotent : LocallyCompactSpace (leviUnipotent F n β γ) :=
  isClosedEmbedding_leviUnipotent.locallyCompactSpace
variable (F n β γ) in

def leviUnipotentToUnipotent : leviUnipotent F n β γ →* unipotentRadical F n γ where
  toFun u := ⟨((u : levi F n β) : GL (Fin n) F), Subgroup.mem_subgroupOf.1 u.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
end Compact
section Functor
variable {U U' U'' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup U''] [Module ℂ U''] {σ : Representation ℂ (levi F n β) U}
  {σ' : Representation ℂ (levi F n β) U'} {σ'' : Representation ℂ (levi F n β) U''}
variable (γ) in

def restrictLeviUnipotent (f : Representation.IntertwiningMap σ σ') :
    Representation.IntertwiningMap (σ.comp (leviUnipotent F n β γ).subtype)
      (σ'.comp (leviUnipotent F n β γ).subtype) :=
  ⟨f.toLinearMap, fun u => f.isIntertwining' u⟩
def leviJacquetMap (h : Refines β γ) (f : Representation.IntertwiningMap σ σ') :
    Representation.IntertwiningMap (leviJacquetRep h σ) (leviJacquetRep h σ') :=
  ⟨Representation.Coinvariants.map _ _ (restrictLeviUnipotent γ f), fun m =>
    Representation.Coinvariants.hom_ext (LinearMap.ext fun v => by
      simp only [LinearMap.coe_comp, Function.comp_apply, leviJacquetRep_mk, map_smul,
        Representation.Coinvariants.map_mk]
      congr 2
      exact Representation.IntertwiningMap.isIntertwining _ _ f (h.leviIncl F m) v)⟩
end Functor
end Parabolic
end GroundTheory.Automorphic


