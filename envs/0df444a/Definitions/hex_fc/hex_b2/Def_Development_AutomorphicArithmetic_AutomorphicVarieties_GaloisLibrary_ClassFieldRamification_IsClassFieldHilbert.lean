-- Prove2me | Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:35.611376+00:00
-- url     : https://prove2.me/theorems/fcb2b9e4-5ce1-5ed2-abf7-f4813a9dd9b8
-- title:
--   Is Class Field Hilbert
-- statement:
--   Definitions and structural lemmas for Is Class Field Hilbert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/IsClassFieldHilbert.lean

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum
namespace UpperTheory.V.CF
section Art
variable (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H] [Algebra K H]
def IsArt (φ : ClassGroup (𝓞 K) →* Gal(H/K)) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 H)), w.asIdeal.LiesOver v.asIdeal →
    IsArithFrobAt (𝓞 K) (φ (primeCl v)) w.asIdeal
structure IsClassField (B : Subgroup (ClassGroup (𝓞 K))) : Prop where
  ab : IsAbelianGalois K H
  unr : GroundTheory.Global.IsUnramifiedEverywhere K H
  art : ∃ φ : ClassGroup (𝓞 K) →* Gal(H/K), IsArt K H φ ∧ Function.Surjective φ ∧ φ.ker = B
end Art
section Tower
variable (k K H : Type) [Field k] [Field K] [Field H] [Algebra k K] [Algebra K H] [Algebra k H] [IsScalarTower k K H]
def relIncl : Gal(H/K) →* Gal(H/k) := AlgEquiv.restrictScalarsHom k
def resTo [Normal k K] : Gal(H/k) →* Gal(K/k) := AlgEquiv.restrictNormalHom K
end Tower
def UnramAt (L : Type) [Field L] [NumberField L] (p : ℕ) : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P → P.ramificationIdx ℤ = 1
def phi (p : ℕ) (P : Type) [Group P] : Subgroup P := Subgroup.closure (Set.range fun g : P => g ^ p) ⊔ commutator P
theorem commutator_le_phi (p : ℕ) (P : Type) [Group P] : commutator P ≤ phi p P := le_sup_right
instance phi_normal (p : ℕ) (P : Type) [Group P] : (phi p P).Normal where
  conj_mem n hn g := by
    have h : g * n * g⁻¹ * n⁻¹ ∈ phi p P :=
      commutator_le_phi p P (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have := mul_mem h hn
    rwa [inv_mul_cancel_right] at this
def aug (R G : Type) [CommRing R] [Group G] : MonoidAlgebra R G →ₐ[R] R := MonoidAlgebra.lift R R G 1
def augIdeal (R G : Type) [CommRing R] [CommGroup G] : Ideal (MonoidAlgebra R G) :=
  Ideal.span (Set.range fun g : G => MonoidAlgebra.of R G g - 1)
def pStar (p : ℕ) : ℤ := (-1) ^ (p / 2) * p
example : pStar 7 = -7 := by decide
example : pStar 5 = 5 := by decide
end UpperTheory.V.CF
end


