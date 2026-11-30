-- Prove2me | Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorus
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorus
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:32:03.231472+00:00
-- url     : https://prove2.me/theorems/af617e23-bd0c-5d31-86c7-fbdd9933b64e
-- title:
--   Is Mon Hom Generic Fibre Kernel Torus
-- statement:
--   Definitions and structural lemmas for Is Mon Hom Generic Fibre Kernel Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsMonHomGenericFibreKernelTorus.lean

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosFieldStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
namespace GlobalTheory.ZJ.KerSubgroup
open SplitPull
def Rel {X Y : Scheme.{0}} (C : Charts X) (a : {i // C.wt i = C.c₀}) {d : ℕ} (j : Fin d → C.I)
    (k₁ k₂ k₃ e : Y ⟶ X) : Prop :=
  ∃ (h₁ : ⊤ ≤ k₁ ⁻¹ᵁ C.W a) (h₂ : ⊤ ≤ k₂ ⁻¹ᵁ C.W a) (h₃ : ⊤ ≤ k₃ ⁻¹ᵁ C.W a) (h : ⊤ ≤ e ⁻¹ᵁ C.W a),
    (∀ l, C.wt l = C.c₀ → (k₁.appLE _ ⊤ h₁).hom (C.r a l) = (e.appLE _ ⊤ h).hom (C.r a l) ∧
      (k₂.appLE _ ⊤ h₂).hom (C.r a l) = (e.appLE _ ⊤ h).hom (C.r a l) ∧
      (k₃.appLE _ ⊤ h₃).hom (C.r a l) = (e.appLE _ ⊤ h).hom (C.r a l)) ∧
    ∀ n, (k₁.appLE _ ⊤ h₁).hom (C.r a (j n)) * (k₂.appLE _ ⊤ h₂).hom (C.r a (j n)) =
      (k₃.appLE _ ⊤ h₃).hom (C.r a (j n)) * (e.appLE _ ⊤ h).hom (C.r a (j n))
variable {S : Scheme.{0}} {H : Over S} [GrpObj H]
end GlobalTheory.ZJ.KerSubgroup
end


