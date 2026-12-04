-- Prove2me | Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:38.80975+00:00
-- url     : https://prove2.me/theorems/27df84c2-bc10-550d-9005-17d8cabaf6d9
-- title:
--   Int WAPlaces
-- statement:
--   Definitions and structural lemmas for Int WAPlaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
namespace Formalism.L2.KerInert.WAP
def fixF (E : Type) [Field E] [StarRing E] : Subfield E :=
  RingHom.eqLocusField (starRingEnd E) (RingHom.id E)
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem mem_fixF {x : E} : x ∈ fixF E ↔ star x = x := Iff.rfl
def sig (E : Type) [Field E] [StarRing E] : E →ₐ[fixF E] E :=
  { starRingEnd E with commutes' := fun r => r.2 }
def cj (E : Type) [Field E] [StarRing E] : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom (starRingEnd E)
def phi (E : Type) [Field E] [StarRing E] : 𝓞 (fixF E) →+* 𝓞 E :=
  RingOfIntegers.mapRingHom (algebraMap (fixF E) E)
end Formalism.L2.KerInert.WAP
namespace Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def tau (y : E) : E →ₗ[fixF E] fixF E where
  toFun e := ⟨e * y + star (e * y), by rw [mem_fixF, star_add, star_star, add_comm]⟩
  map_add' a b := Subtype.ext (by
    show (a + b) * y + star ((a + b) * y) = (a * y + star (a * y)) + (b * y + star (b * y))
    rw [add_mul, star_add]
    ring)
  map_smul' c e := Subtype.ext (by
    show ((c : E) * e) * y + star (((c : E) * e) * y) = (c : E) * (e * y + star (e * y))
    rw [star_mul', star_mul', star_mul', show star (c : E) = c from c.2]
    ring)
def Phi (v : HeightOneSpectrum (𝓞 (fixF E))) (y : E) :
    E ⊗[fixF E] v.adicCompletion (fixF E) →ₗ[fixF E] v.adicCompletion (fixF E) :=
  (TensorProduct.lid (fixF E) (v.adicCompletion (fixF E))).toLinearMap ∘ₗ (tau y).rTensor _
end Formalism.L2.KerInert.WAP
namespace Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def LocInt (v : HeightOneSpectrum (𝓞 (fixF E))) (e : E) : Prop :=
  ∃ (a : 𝓞 E) (s : 𝓞 (fixF E)), s ∉ v.asIdeal ∧ algebraMap (𝓞 E) E (phi E s) * e = algebraMap (𝓞 E) E a
variable {v : HeightOneSpectrum (𝓞 (fixF E))}
end Formalism.L2.KerInert.WAP
namespace Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def glOf {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (h : M ∈ Matrix.unitaryGroup (Fin n) E) : GL (Fin n) E :=
  ⟨M, star M, Matrix.mem_unitaryGroup_iff.mp h, Matrix.mem_unitaryGroup_iff'.mp h⟩
def toEquiv {n : ℕ} (γ : GL (Fin n) E) : PI.UG.Sp E n ≃ₗ[E] PI.UG.Sp E n :=
  LinearEquiv.ofLinear (Matrix.toLin' (γ : Matrix (Fin n) (Fin n) E))
    (Matrix.toLin' ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])
def MLoc (v : HeightOneSpectrum (𝓞 (fixF E))) {n : ℕ} (M : Matrix (Fin n) (Fin n) E) : Prop := ∀ i j, LocInt v (M i j)
variable {v : HeightOneSpectrum (𝓞 (fixF E))} {n : ℕ}
end Formalism.L2.KerInert.WAP
namespace Formalism.L2.KerInert.WAP
end Formalism.L2.KerInert.WAP
namespace Formalism.L2.KerInert
end Formalism.L2.KerInert


