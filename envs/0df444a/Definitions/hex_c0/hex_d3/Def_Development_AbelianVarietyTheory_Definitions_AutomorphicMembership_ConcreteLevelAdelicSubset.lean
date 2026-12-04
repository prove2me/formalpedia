-- Prove2me | Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:46:50.807874+00:00
-- url     : https://prove2.me/theorems/c0d340b2-40a6-5314-aad5-fddcb58d0fe3
-- title:
--   Concrete Level Adelic Subset
-- statement:
--   Definitions and structural lemmas for Concrete Level Adelic Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ConcreteLevelAdelicSubset.lean

import Mathlib
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.SRe
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV
  Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  MeasureTheory NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G' : Type} [Group G'] [Fintype G'] {Pl0 T : Type} {A : FamIn D.what₂.LL G' Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
abbrev JR (R : RealDat D A Ks) (F : Face D A) : Set (GA D (Yc D 0)) := levS (Yc D 0) (R.βY 0) (R.dat0 (R.levR F true))
abbrev chiR (R : RealDat D A Ks) (F : Face D A) : GA D (Yc D 0) → ℂ := levChi (Yc D 0) (R.βY 0) (R.dat0 (R.levR F true))
abbrev MultR (R : RealDat D A Ks) (F : Face D A) : Submodule ℂ (MMap (MP R)) := Mult R.θ (R.MY 0) (JR R F) (chiR R F)
def DallTie (R : RealDat D A Ks) (F : Face D A) : Prop := D.what₂.Dall = Module.finrank ℂ (MultR R F)
def concreteLevelAdelicSubset (X : HidaSetting D) : Set X.B.I.GA := {x | x.1 = 1 ∧ x.2 ∈ X.K2}
def adelicCharacterOfHidaSetting (X : HidaSetting D) : X.B.I.GA → ℂ := fun x => star (X.chi2 x.2)
def GrpPin (R : RealDat D A Ks) : Prop :=
  ∃ (eR : G' ≃* G0g D.nd) (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ R.Pg)
      (iso : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1) ≃+* kP (plg kv).1),
    (∀ kv, ((plg kv : R.Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2) ∧
    (∀ g, D.what₂.embLL ((idemOf A.X).coeff g) = D.ntypes.e0.coeff (eR g)) ∧ (∀ kv, R.C.P.Div kv.1 (plg kv).1) ∧
      ∀ g kv, R.eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) (eR g kv)
structure SeeAt (R : RealDat D A Ks) (F : Face D A) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D)
    (t : GA D (D.sp.Y 0)) : Prop where

  fin : t ∈ GfC (Yc D 0)

  conj : ConjLevel t⁻¹ (JR R F) (chiR R F) (iotaX X h ⁻¹' concreteLevelAdelicSubset X) (fun k => adelicCharacterOfHidaSetting X (iotaX X h k))

  mat : RowLevelMatchAt R F X h t
def conjRows (X : HidaSetting D) : Submodule ℂ (L2X X) := (HHX X).comap (conjL (muX X)).toLinearEquiv.toLinearMap
def EvalOn (R : RealDat D A Ks) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (t : GA D (D.sp.Y 0))
    (v₀ : (MP R).Vec) (c : ℝ) (E : Submodule ℂ (MMap (MP R))) (E' : Submodule ℂ (L2X X)) : Prop :=
  ∃ J : E ≃ₗ[ℂ] E', ∀ S : E,
    ((J S : E') : L2X X) =ᵐ[muX X] (fun x => ev (MP R) v₀ (S : MMap (MP R)) ((iotaX X h).symm x * t)) ∧
      ‖((J S : E') : L2X X)‖ ^ 2 = c * (ipM (MP R) R.ν0 R.fd0 (S : MMap (MP R)) (S : MMap (MP R))).re
def RowJ (R : RealDat D A Ks) (eE : D.what₂.EE →ₗ[ℂ] R.HE.H) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D)
    (G : GoodOp X) (t : GA D (D.sp.Y 0)) (j : D.what₂.EE ≃ₗᵢ[ℂ] EEC X G) : Prop :=
  ∃ v₀ : (MP R).Vec, (∀ τ, ‖(v₀ τ : (MP R).H τ)‖ = 1) ∧ ∃ a : ℝ, 0 < a ∧ ∀ x : D.what₂.EE,
    ((j x : EEC X G) : L2X X) =ᵐ[muX X] fun g => (a : ℂ) * ev (MP R) v₀ (R.HE.e (eE x)) ((iotaX X h).symm g * t)
example (X : HidaSetting D) (k : X.B.I.Gf) (hk : k ∈ X.K2) :
    ((1, k) : X.B.I.GA) ∈ concreteLevelAdelicSubset X ∧ adelicCharacterOfHidaSetting X (1, k) = star (X.chi2 k) := ⟨⟨rfl, hk⟩, rfl⟩
example (R : RealDat D A Ks) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (t : GA D (D.sp.Y 0))
    (v₀ : (MP R).Vec) (x : X.B.I.GA) : ev (MP R) v₀ 0 ((iotaX X h).symm x * t) = 0 := by
  rw [map_zero]; rfl
end GlobalTheory.Mem.SRe
end


