-- Prove2me | Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:33:42.295812+00:00
-- url     : https://prove2.me/theorems/83d9d96d-bcc1-465c-909d-39749bca4cf9
-- title:
--   Place Label Teichmuller
-- statement:
--   Definitions and structural lemmas for Place Label Teichmuller, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
section BoundedBy'
open Formalism.BasicNotions Formalism.MainNotions
section Len
variable {R : Type} [CommRing R]
end Len
section Drop
variable {O K V X : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
    [FiniteDimensional K V] [DecidableEq X]
    (T : Subalgebra O (X → O)) (act : T →ₐ[O] (V →ₗ[K] V))
end Drop
end BoundedBy'
section Tensor
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
def tens (a : ∀ i, MonoidAlgebra ℂ (G i)) : MonoidAlgebra ℂ (∀ i, G i) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => ∏ i, (a i).coeff (g i))
variable [DecidableEq ι]
def plc (i : ι) (a : MonoidAlgebra ℂ (G i)) : MonoidAlgebra ℂ (∀ i, G i) :=
  tens (Function.update (fun _ => 1) i a)
end Tensor
section Good
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
  {P : ι → Type} [∀ i, Fintype (P i)]
open Classical in

def eGood (E : ∀ i, P i → MonoidAlgebra ℂ (G i)) (good : (∀ i, P i) → Prop) :
    MonoidAlgebra ℂ (∀ i, G i) :=
  ∑ p : ∀ i, P i, if good p then tens (fun i => E i (p i)) else 0
variable (E : ∀ i, P i → MonoidAlgebra ℂ (G i)) (good : (∀ i, P i) → Prop)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
open Classical in

def onC {A : Type} [Ring A] [Algebra ℂ A] (Φ : Subalgebra.center ℂ A →ₐ[ℂ] Module.End ℂ W) (z : A) :
    Module.End ℂ W :=
  if h : z ∈ Subalgebra.center ℂ A then Φ ⟨z, h⟩ else 0
end Good
section Record
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
local instance factG (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroG (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
def ESer (kv : Σ k : Fin 2, D.nd.PlG k) (p : Fin D.R.r → ZMod (D.host.g kv.1)) :
    MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :=
  D.ntypes.eSer kv.1 (Formalism.CyclotomicNorms.monicOf p)
def goodVec (p : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1)) : Prop :=
  D.ntypes.goodTuple (fun k v => Formalism.CyclotomicNorms.monicOf (p ⟨k, v⟩))
variable [DecidableEq (Σ k : Fin 2, D.nd.PlG k)]
end Record
section Record2
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
local instance factG' (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroG' (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
def labVec (σ' : D.ntypes.Par) (kv : Σ k : Fin 2, D.nd.PlG k) : Fin D.R.r → ZMod (D.host.g kv.1) :=
  fun i => (D.ntypes.labPar kv.1 σ' kv.2).coeff i
end Record2
section ClauseA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
section GoodTr
variable {g : ℕ} [Fact g.Prime]
def bigM (g N : ℕ) : ℕ := ∏ d ∈ Finset.Icc 1 N, (g ^ d - 1)
end GoodTr
end ClauseA
section DualAmb
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
section Poly
variable {g : ℕ} [Fact g.Prime]
end Poly
variable (D : D7)
local instance factGd (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroGd (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
def dualT (σ' : D.ntypes.Par) (k : Fin 2) (v : D.nd.PlG k) : (ZMod (D.host.g k))[X] :=
  ArithmeticCylinders.dualLab D k (D.ntypes.labPar k σ' v)
def dualVec (σ' : D.ntypes.Par) (kv : Σ k : Fin 2, D.nd.PlG k) : Fin D.R.r → ZMod (D.host.g kv.1) :=
  fun i => (dualT D σ' kv.1 kv.2).coeff i
end DualAmb
section RecordA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
local instance factG'' (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
local instance neZeroG'' (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
def ActsBy (τ : ℂ ≃+* ℂ) (k : Fin 2) (a : ℕ) : Prop :=
  ∀ z : ℂ, z ^ bigM (D.host.g k) D.R.r = 1 → τ z = z ^ a
variable {D}
variable (D)
def actVec (τ : ℂ ≃+* ℂ) (p : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1)) :
    ∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1) :=
  fun kv i => (ArithmeticCylinders.labAct D τ kv.1 (Formalism.CyclotomicNorms.monicOf (p kv))).coeff i
variable {D}
variable (D)
end RecordA
end Formalism.MainNotions.N.PlaceLabelTeichmuller


