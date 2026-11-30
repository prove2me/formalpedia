-- Prove2me | Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:19:19.219997+00:00
-- url     : https://prove2.me/theorems/6b903663-75bc-509f-ae2e-b8edbc5d0b8e
-- title:
--   Socle One
-- statement:
--   Definitions and structural lemmas for Socle One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/StrictDominance/SatakeSocle/SocleOne.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
namespace PositivityTheory.SphericalProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def msOne {n : ℕ} (ξ : Fin n → kˣ →* ℂˣ) (hξ : ∀ i, IsUnram (ξ i)) : Multiset (Segment k) :=
  Finset.univ.val.map fun i =>
    Segment.single (IrrGL.ofChar (ξ i) (isSmoothChar_of_isUnram (hξ i))) (IrrGL.isCusp_ofChar _ _)
variable (k) in

def atUnif {n : ℕ} (ξ : Fin n → kˣ →* ℂˣ) : Fin n → ℂˣ := fun i => ξ i (Zls.unifU k)
def AbsAnti {n : ℕ} (α : Fin n → ℂˣ) : Prop := Antitone fun i => ‖((α i : ℂˣ) : ℂ)‖
def SocleOne : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (n : ℕ) (ξ : Fin n → kˣ →* ℂˣ) (hξ : ∀ i, IsUnram (ξ i)), AbsAnti (atUnif k ξ) →
    ∀ hd : ∑ a, (IrrGL.ofChar (ξ a) (isSmoothChar_of_isUnram (hξ a))).1 = n,
      (∃ x : IrrGL k, x.1 = n ∧ IsL (msOne ξ hξ) x.rep) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
        IsL (msOne ξ hξ) π → IsSocle π (prodIrr (fun a => IrrGL.ofChar (ξ a) (isSmoothChar_of_isUnram (hξ a))) hd)
def LOneSat : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (n : ℕ) (ξ : Fin n → kˣ →* ℂˣ) (hξ : ∀ i, IsUnram (ξ i))
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π →
      (IsL (msOne ξ hξ) π ↔ HasSatake π (atUnif k ξ))
def ExpSat : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (n : ℕ) (hd : ∑ _a : Fin n, 1 = n) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → IsAdmissible π → π.IsIrreducible →
    ∀ (ξ : Fin n → kˣ →* ℂˣ), (∀ i, IsUnram (ξ i)) → AbsAnti (atUnif k ξ) →
    (∃ v : Jacquet π (unipRad k (stdBlocks (fun _ : Fin n => 1) hd)), v ≠ 0 ∧
      ∀ t : Levi k (fun _ : Fin n => Fin 1),
        v ∈ Module.End.maxGenEigenspace (jac (stdBlocks (fun _ : Fin n => 1) hd) π t) (PositivityTheory.Lbc.torusChar ξ t)) →
    HasSatake π (atUnif k ξ)
def SatExp : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (n : ℕ) (hd : ∑ _a : Fin n, 1 = n) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → ∀ α : Fin n → ℂˣ, HasSatake π α → AbsAnti α →
    ∃ v : Jacquet π (unipRad k (stdBlocks (fun _ : Fin n => 1) hd)), v ≠ 0 ∧
      ∀ t : Levi k (fun _ : Fin n => Fin 1),
        v ∈ Module.End.maxGenEigenspace (jac (stdBlocks (fun _ : Fin n => 1) hd) π t)
          (PositivityTheory.Lbc.torusChar (fun i => unrChar k (α i)) t)
def ProdSph : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (c N : ℕ) (σ : Fin c → IrrGL k) (hd : ∑ a, (σ a).1 = N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GL (Fin N) k) V), IsSmooth τ → τ.IsIrreducible → IsSubquotient τ (prodIrr σ hd) →
    IsSpherical τ →
      (∀ a, IsSpherical (σ a).rep) ∧ (∃ β : Fin N → ℂˣ, HasSatake τ β) ∧
      ∀ α : ∀ a, Fin (σ a).1 → ℂˣ, (∀ a, HasSatake (σ a).rep (α a)) →
        ∀ β : Fin N → ℂˣ, HasSatake τ β → Finset.univ.val.map β = ∑ a, Finset.univ.val.map (α a)
end PositivityTheory.SphericalProduct
end


