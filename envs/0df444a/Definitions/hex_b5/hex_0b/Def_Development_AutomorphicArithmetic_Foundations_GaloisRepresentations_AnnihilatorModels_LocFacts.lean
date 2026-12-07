-- Prove2me | Definitions.hex_b5.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:04:58.198715+00:00
-- url     : https://prove2.me/theorems/b50bedba-fe9d-598e-aecf-c259c154390d
-- title:
--   Loc Facts
-- statement:
--   Definitions and structural lemmas for Loc Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/LocFacts.lean

import Mathlib
import Definitions.hex_2b.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleOfCrystalline
import Definitions.hex_b5.hex_ed.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_HkOfPush
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Gal.crystallineComparison.Br
def LocFacts : Prop := ∀ (A : Type) [CommRing A] (a t : A), (∃ r : ℕ, a ∣ t ^ r) →
  (∀ x : Formalism.Per6.Loc2 a t, ∃ (r : ℕ) (y : A), Formalism.Per6.Loc2.mk₀ a t t ^ r * x = Formalism.Per6.Loc2.mk₀ a t y) ∧
    ∀ y : A, Formalism.Per6.Loc2.mk₀ a t y = 0 → ∃ r : ℕ, t ^ r * y = 0
def ActEq : Prop := ∀ (l : ℕ) [Fact l.Prime], (∀ (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (g : K.fixingSubgroup) (x : Acris l),
    galA g x = GroundTheory.PAdicHodge.ACris.galCris (Formalism.Per6.toBot g.1) x) ∧ ∀ z : ℤ_[l], Formalism.Per6.zB l z = Formalism.Per6.cB l (zA l z)
def PBTied : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ K : FinExt l,
  ∃ (B : PB l K.1) (e : P.R.B ≃ₐ[ℚ_[l]] B.C), (∀ (g : ↥(GK K)) b, e (P.actQ (g : GQ l) b) = B.σ g (e b)) ∧ (∀ b, e (P.φB b) = B.φ (e b)) ∧
    Function.Injective B.φ
def AnnDrop : Prop := ∀ (F G B C : Type) [Field F] [Group G] [CommRing B] [Algebra F B] [CommRing C] [Algebra F C] (σ : G → End F B)
  (φ : B →ₐ[F] B) (s : G → (C →ₐ[F] C)) (ψ : C →ₐ[F] C) (e : B ≃ₐ[F] C), (∀ g b, e (σ g b) = s g (e b)) → (∀ b, e (φ b) = ψ (e b)) →
  Function.Injective ψ → ∀ (V : Type 1) [AddCommGroup V] [Module F V] (V₀ : Type) [AddCommGroup V₀] [Module F V₀] (i : V ≃ₗ[F] V₀)
    (act : G → End F V) (ρ : Representation F G V₀), (∀ g v, ρ g (i v) = i (act g v)) → ∀ (f q n N : ℕ) (A : Fin (n + 1) → End F V)
    (T : ℕ → End F V₀), (∀ (j : Fin (n + 1)) v, T j (i v) = i (A j v)) →
    (∀ x : V ⊗[F] C, (∀ g, TensorProduct.map (act g) (s g).toLinearMap x = x) →
      ∑ j : Fin (n + 1), ((-1) ^ (j : ℕ) * (q : ℤ) ^ ((j : ℕ).choose 2)) • TensorProduct.map (A j) (ψ.toLinearMap ^ (f * (n - j + N))) x = 0) →
    AnnD σ (φ.toLinearMap ^ f) q n ρ T
def FinAll : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
  [IsDomain (OK l K)] [IsDiscreteValuationRing (OK l K)] (f : ℕ), 0 < f → Nat.card (IsLocalRing.ResidueField (OK l K)) = l ^ f →
  ∀ (ϖ : OK l K), Irreducible ϖ → ∀ (M : Model l K), M.Sm → ∀ (n j : ℕ) (T : Fin (n + 1) → Corr l M.X)
    (hr : ∀ i, (T i).r ≫ M.p = (T i).p ≫ M.p), PtId l (l ^ f) n (fn M.p ϖ) T →
  ∀ A : Fin (n + 1) → (M.V j →ₗ[ℚ_[l]] M.V j), (∀ i, IsHk M (T i) (hr i) j (A i)) → ∀ B₀ : PB l K, ∃ N : ℕ, ∀ x, IsInv B₀ M j x →
    ∑ i : Fin (n + 1), ((-1) ^ (i : ℕ) * ((l ^ f : ℕ) : ℤ) ^ ((i : ℕ).choose 2)) •
      TensorProduct.map (A i) (B₀.φ.toLinearMap ^ (f * (n - i + N))) x = 0
def AnnModel : Prop := FinAll → ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (K : FinExt l)
  [IsDomain (OK l K.1)] [IsDiscreteValuationRing (OK l K.1)] (f : ℕ), 0 < f → Nat.card (IsLocalRing.ResidueField (OK l K.1)) = l ^ f →
  ∀ (ϖ : OK l K.1), Irreducible ϖ → ∀ (M : Model l K.1), M.Sm → ∀ (n j : ℕ) (T : Fin (n + 1) → Corr l M.X)
    (hr : ∀ i, (T i).r ≫ M.p = (T i).p ≫ M.p), PtId l (l ^ f) n (fn M.p ϖ) T →
  ∀ A : Fin (n + 1) → (M.V j →ₗ[ℚ_[l]] M.V j), (∀ i, IsHk M (T i) (hr i) j (A i)) →
  ∀ (V₀ : Type) [AddCommGroup V₀] [Module ℚ_[l] V₀] (i : M.V j ≃ₗ[ℚ_[l]] V₀) (ρ : Representation ℚ_[l] ↥(GK K) V₀),
    (∀ g v, ρ g (i v) = i (M.act j g v)) → ∀ T₀ : ℕ → End ℚ_[l] V₀, (∀ (a : Fin (n + 1)) v, T₀ a (i v) = i (A a v)) →
    AnnD (σCr P K) (ψCr P f) (l ^ f) n ρ T₀
end UpperTheory.Gal.crystallineComparison.Br


