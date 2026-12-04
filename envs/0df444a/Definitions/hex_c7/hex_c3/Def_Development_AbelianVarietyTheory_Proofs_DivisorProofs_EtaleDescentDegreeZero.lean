-- Prove2me | Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentDegreeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentDegreeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:16:32.278349+00:00
-- url     : https://prove2.me/theorems/c7c33a2b-45e0-57f1-8683-abe46cde1cbe
-- title:
--   Etale Descent Degree Zero
-- statement:
--   Definitions and structural lemmas for Etale Descent Degree Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDescentDegreeZero.lean

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwistStatement
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Simplicial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.EtC.DescZero
variable {R : Type} [CommRing R]
end GlobalTheory.EtC.DescZero
namespace GlobalTheory.EtC.DescZero
def incl2 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Fin 2 → (B →+* B ⊗[A] B) :=
  ![(Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom,
    (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom]
end GlobalTheory.EtC.DescZero
namespace GlobalTheory.EtC.DescZero
def cπ {Y X : Scheme.{0}} (f : Y ⟶ X) (n : ℕ) (k : Fin (n + 1)) : (cech f).obj (op ⦋n⦌) ⟶ (sch.obj Y).obj (op ⦋0⦌) :=
  WidePullback.π (fun _ : Fin (n + 1) => yoneda.map f) k
end GlobalTheory.EtC.DescZero
namespace GlobalTheory.EtC.DescZero
end GlobalTheory.EtC.DescZero
end


