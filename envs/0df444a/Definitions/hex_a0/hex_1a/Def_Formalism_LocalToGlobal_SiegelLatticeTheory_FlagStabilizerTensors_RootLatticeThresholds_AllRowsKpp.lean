-- Prove2me | Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:49:36.827476+00:00
-- url     : https://prove2.me/theorems/a01ab698-d045-5157-b62d-f16cc000ec33
-- title:
--   All Rows Kpp
-- statement:
--   Definitions and structural lemmas for All Rows Kpp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_88.hex_1c.Thm_Formalism_L2_SG_Count_level_set_le_compact
import Theorems.hex_66.hex_53.Thm_Formalism_SLP_GlobalBoundRefinements_P_JJ
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
def JPred (kk s : ℕ) {N g : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod g)) : Prop :=
  IsUniUp M ∧ ∀ a, s ≤ a → a < s + kk → entN M a (s + kk) = 0
variable {D : D7}
abbrev cjM (P γ : G0g D.nd) (kv : Σ k : Fin 2, D.nd.PlG k) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)) :=
  (((P kv)⁻¹ * γ kv * P kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1)))
def KppShape (X : HidaSetting D) : Prop :=
  ∃ (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ), (∀ kv, ψ kv ≠ 1) ∧
    ∀ x : KSub X.B.I,
      ((x : X.B.I.Gf) ∈ X.K2 ↔ ∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv)) ∧
      ((x : X.B.I.Gf) ∈ X.K2 → X.chi2 x = ∏ kv, ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv)))
def KppFwd (X : HidaSetting D) : Prop :=
  ∃ (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ), (∀ kv, ψ kv ≠ 1) ∧
    ∀ x : KSub X.B.I, (x : X.B.I.Gf) ∈ X.K2 →
      (∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv)) ∧
      X.chi2 x = ∏ kv, ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv))
open Classical in

def JJ (P : G0g D.nd) : Finset (G0g D.nd) :=
  Finset.univ.filter fun γ => ∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P γ kv)
def cJ (D : D7) (g : ℕ) : ℕ :=
  Nat.card {A : GL (Fin D.R.r) (ZMod g) // Formalism.MainNotions.StandardLattice.IsRowLev D.R.k (D.R.m / 2 - 1)
    (A : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod g))}
section Count
open PI.MassDataKppVolLemmas
variable (X : HidaSetting D)
def KgSub : Subgroup X.B.I.Gf where
  carrier := X.B.I.Kg X.B.g
  mul_mem' := fun hx hy => Kg_mul' X.B.I X.B.g hx hy
  one_mem' := one_mem_Kg' X.B.I X.B.g
  inv_mem' := fun hx => Kg_inv' X.B.I X.B.g hx
abbrev concreteLevelAdelicSubset : Subgroup X.B.I.Gf := levelSubgroupOfCharacter X (Formalism.L2.SG.Closed.level_subgroup_is_group X)
theorem le3 : concreteLevelAdelicSubset X ≤ KSub X.B.I := fun x hx => Formalism.L2.SG.Count.level_set_le_compact X hx
def rho2 : concreteLevelAdelicSubset X →* G0g D.nd := (rhoX X).comp (Subgroup.inclusion (le3 X))
variable {X}
end Count
end Formalism.L2.SG.Pf.AllRowsKpp


