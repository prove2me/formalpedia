-- Prove2me | Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:40:08.481157+00:00
-- url     : https://prove2.me/theorems/70961401-92cb-5eed-97e5-35648a8cd039
-- title:
--   Parabolic Induction In Stages Product Of Products
-- statement:
--   Definitions and structural lemmas for Parabolic Induction In Stages Product Of Products, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionInStagesProductOfProducts.lean

import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.ProdReorder
namespace GlobalTheory.ProdFlatten
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
structure BR (k : Type) [Field k] (n : ℕ) : Type 1 where

  V : Type
  [ac : AddCommGroup V]
  [smul : Module ℂ V]

  ρ : Representation ℂ (GL (Fin n) k) V
attribute [instance] BR.ac BR.smul
def one (w : IrrGL k) : BR k w.1 := ⟨_, w.rep⟩
def two {r t N : ℕ} (e : r + t = N) (A : BR k r) (C : BR k t) : BR k N :=
  ⟨_, ind₂ (stdSum e) (extTensor A.ρ C.ρ)⟩
def mp {d M : ℕ} (N : Fin d → ℕ) (hM : ∑ i, N i = M) (A : ∀ i, BR k (N i)) : BR k M :=
  ⟨_, multiProd (stdBlocks N hM) fun i => (A i).ρ⟩
def pr {a N : ℕ} (x : Fin a → IrrGL k) (hx : ∑ i, (x i).1 = N) : BR k N :=
  mp (fun i => (x i).1) hx fun i => one (x i)
def Iso {n : ℕ} (A C : BR k n) : Prop := Nonempty (A.ρ.Equiv C.ρ)
def Sm {n : ℕ} (A : BR k n) : Prop := IsSmooth A.ρ
attribute [irreducible] one two mp pr Iso Sm
end GlobalTheory.ProdFlatten


