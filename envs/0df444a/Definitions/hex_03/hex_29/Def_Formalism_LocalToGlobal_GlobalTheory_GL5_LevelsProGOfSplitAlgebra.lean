-- Prove2me | Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:40:28.020179+00:00
-- url     : https://prove2.me/theorems/03291537-75bf-5c72-b43c-aaa23907024a
-- title:
--   Levels Pro GOf Split Algebra
-- statement:
--   Definitions and structural lemmas for Levels Pro GOf Split Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/LevelsProGOfSplitAlgebra.lean

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
import Theorems.hex_08.hex_6d.Thm_Formalism_UG_P_pairMat_mul_eq_one
import Theorems.hex_9a.hex_49.Thm_Formalism_UG_P_split_conj_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
section Ring
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [IsNoetherianRing R]
end Ring
section Iw
variable {F : Type} [Field F] [NumberField F]
end Iw
open Formalism.UG.P
section Lift
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
def splitLift (J₁ : Matrix n n R) (hJ : IsUnit J₁.det) (u : GL n R) : GL n (R × R) :=
  ⟨pairMat (u : Matrix n n R) (J₁ * ((u⁻¹ : GL n R) : Matrix n n R) * J₁⁻¹)ᵀ,
   pairMat ((u⁻¹ : GL n R) : Matrix n n R) (J₁ * (u : Matrix n n R) * J₁⁻¹)ᵀ,
   pairMat_mul_eq_one u.mul_inv
     (by rw [← Matrix.transpose_mul, split_conj_mul J₁ hJ u.mul_inv, Matrix.transpose_one]),
   pairMat_mul_eq_one u.inv_mul
     (by rw [← Matrix.transpose_mul, split_conj_mul J₁ hJ u.inv_mul, Matrix.transpose_one])⟩
end Lift
section Link
def LocalEndHomeo : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (τ : v.adicCompletion F →+* v.adicCompletion F),
    Continuous τ ∧ ∃ τ' : v.adicCompletion F →+* v.adicCompletion F, Continuous τ' ∧ ∀ a, τ (τ' a) = a
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def SplitGAlg (D : D7) (Lv : LevelData D) : Prop :=
  ∀ (u : D.what₂.Word) (i : Fin 2) (v : HeightOneSpectrum (𝓞 D.host.F))
    (h : ((D.host.g i : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal) (a : v.adicCompletion D.host.F),
    (Lv u).splitG i v h ((1 : D.host.E) ⊗ₜ[D.host.F] a) = (a, a)
end Link
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end


