-- Prove2me | Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:07:29.645853+00:00
-- url     : https://prove2.me/theorems/8a791385-487c-5a8b-84b7-2c148649a43a
-- title:
--   Stickelberger At
-- statement:
--   Definitions and structural lemmas for Stickelberger At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Theorems.hex_5a.hex_52.Thm_UpperTheory_V_Kum_class_map_mk0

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
namespace UpperTheory.V.Stick
section Act
variable (K : Type) [Field K] [NumberField K]
theorem clMap_refl (c : ClassGroup (𝓞 K)) : clMap (RingEquiv.refl K) c = c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [class_map_mk0]
  congr 1
  exact Subtype.ext (Ideal.map_id I.1)
theorem clMap_trans {K K' K'' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field K''] [NumberField K'']
    (τ : K ≃+* K') (τ' : K' ≃+* K'') (c : ClassGroup (𝓞 K)) : clMap (τ.trans τ') c = clMap τ' (clMap τ c) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [class_map_mk0, class_map_mk0, class_map_mk0]
  congr 1
  exact Subtype.ext (Ideal.map_map (I := I.1) (RingOfIntegers.mapRingEquiv τ).toRingHom
    (RingOfIntegers.mapRingEquiv τ').toRingHom).symm
def clRep : Representation ℤ Gal(K/ℚ) (Additive (ClassGroup (𝓞 K))) where
  toFun σ := (MonoidHom.toAdditive (clMap σ.toRingEquiv)).toIntLinearMap
  map_one' := LinearMap.ext fun c => congrArg Additive.ofMul (clMap_refl K c.toMul)
  map_mul' σ τ := LinearMap.ext fun c => congrArg Additive.ofMul (clMap_trans τ.toRingEquiv σ.toRingEquiv c.toMul)
def toQ (G : Type) [Monoid G] : MonoidAlgebra ℤ G →+* MonoidAlgebra ℚ G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)
end Act
variable (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
def sg : (ZMod M)ˣ ≃* Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod M K).symm
def sgO (b : (ZMod M)ˣ) : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (sg M K b).toRingEquiv
def theta : MonoidAlgebra ℚ Gal(K/ℚ) :=
  ∑ b : (ZMod M)ˣ, MonoidAlgebra.single (sg M K b)⁻¹ ((((b : ZMod M).val : ℕ) : ℚ) / M)
def conjI (P : Ideal (𝓞 K)) (b : (ZMod M)ˣ) : Ideal (𝓞 K) := P.comap (sgO M K b)
omit [NeZero M] in

def carry (a b : ZMod M) : ℕ := if M ≤ a.val + b.val then 1 else 0
def StickelbergerAt : Prop :=
  ∀ β γ : MonoidAlgebra ℤ Gal(K/ℚ), toQ _ γ = toQ _ β * theta M K → (clRep K).asAlgebraHom γ = 0
end UpperTheory.V.Stick
end


