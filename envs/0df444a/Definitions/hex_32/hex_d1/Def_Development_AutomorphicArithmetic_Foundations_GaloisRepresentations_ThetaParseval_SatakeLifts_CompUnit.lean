-- Prove2me | Definitions.hex_32.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_CompUnit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_CompUnit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:40:18.455155+00:00
-- url     : https://prove2.me/theorems/32d1b183-ba1a-52fb-a8bb-8f4302ff001c
-- title:
--   Comp Unit
-- statement:
--   Definitions and structural lemmas for Comp Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/CompUnit.lean

import Mathlib
import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CuspRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.TP.Loc
def SatU {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (U : Submodule ℂ (GlobalTheory.UnitaryBC.UA E n → ℂ))
    (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ) : Prop :=
  ∃ τ : SmIrr (GL (Fin n) (w.adicCompletion E)), UpperTheory.TP.CompAt U w τ ∧ HasSatGL w τ.ρ B
def CompUnit : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (U : Submodule ℂ (GlobalTheory.UnitaryBC.UA E n → ℂ)),
    GlobalTheory.UnitaryBC.IsAutRepU U → ∀ w, GlobalTheory.UnitaryBC.IsSplitAt w → ∀ τ : SmIrr (GL (Fin n) (w.adicCompletion E)),
      UpperTheory.TP.CompAt U w τ → IsUnitarisable τ.ρ
def PullGood : Prop :=
  ∀ (k k' : Type) [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Field k'] [TopologicalSpace k'] [IsTopologicalRing k']
    (c : k →+* k'), Continuous c → Function.Surjective c → ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) k') V),
    (IsSmooth ρ → IsSmooth (ρ.comp (Matrix.GeneralLinearGroup.map c) : Representation ℂ (GL (Fin n) k) V)) ∧
    (ρ.IsIrreducible → Representation.IsIrreducible (ρ.comp (Matrix.GeneralLinearGroup.map c) : Representation ℂ (GL (Fin n) k) V)) ∧
    (IsUnitarisable ρ → IsUnitarisable (ρ.comp (Matrix.GeneralLinearGroup.map c) : Representation ℂ (GL (Fin n) k) V))
def PairSat : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n d : ℕ), 2 * n < d → ∀ (v : Pl (maximalRealSubfield E)) (t : E →ₐ[maximalRealSubfield E] Fv (maximalRealSubfield E) v)
    (χX χW : Chr (maximalRealSubfield E) E) (τ : SmIrr (GL (Fin n) ((splitPrime t).adicCompletion E)))
    (τ' : SmIrr (GL (Fin d) ((splitPrime t).adicCompletion E))), UpperTheory.TP.LocPair t χX χW τ τ' → IsUnitarisable τ.ρ →
    UnrAt χX (splitPrime t) → UnrAt χW (splitPrime t) → ∀ B : Multiset ℂˣ, HasSatGL (splitPrime t) τ.ρ B →
      HasSatGL (splitPrime t) τ'.ρ (B.map (· * (val χX (splitPrime t) * (val χW (splitPrime t))⁻¹)) +
        seg (splitPrime t) (val χX (splitPrime t)) (d - n))
def LiftSatU : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n d : ℕ), 2 * n < d → ∀ (Bs : Base (maximalRealSubfield E) E) (χX χW : Chr (maximalRealSubfield E) E)
    (mX mW : InfinitePlace (maximalRealSubfield E) → ℤ) (lam : InfinitePlace (maximalRealSubfield E) → Formalism.BasicNotions.DomWeight n)
    (U : Submodule ℂ (GlobalTheory.UnitaryBC.UA E n → ℂ)) (U' : Submodule ℂ (GlobalTheory.UnitaryBC.UA E d → ℂ)),
    GlobalTheory.UnitaryBC.IsAutRepU U → UpperTheory.TP.IsLift Bs χX χW mX mW lam U U' →
    ∀ w, GlobalTheory.UnitaryBC.IsSplitAt w → UnrAt χX w → UnrAt χW w → ∀ B : Multiset ℂˣ, SatU U w B →
      SatU U' w (B.map (· * (val χX w * (val χW w)⁻¹)) + seg w (val χX w) (d - n))
end UpperTheory.Gal.TP.Loc
end


