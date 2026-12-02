-- Prove2me | Definitions.hex_7e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EtaProductOfTorusBound
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EtaProductOfTorusBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:13:27.862193+00:00
-- url     : https://prove2.me/theorems/7e033f66-5033-5d8e-929d-0f3b6a3e478d
-- title:
--   Eta Product Of Torus Bound
-- statement:
--   Definitions and structural lemmas for Eta Product Of Torus Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EtaProductOfTorusBound.lean

import Mathlib
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Definitions.hex_7b.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_EtaleProductPrimes
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EtaProdCompare
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes GlobalTheory.TorusFrameRigid
section Num
variable (E : Type) [Field E] [NumberField E]
def gap (r m r1 : ℕ) : ℝ := A E r m r1 * (1 + Real.log (2 * Real.pi - 1))
end Num
section Torus
variable {E : Type} [Field E] [NumberField E]
def FixBound (X : PT E) (s : (Fin 1 → Vsp X.dim) → ℂ) (r1 Nc nt i : ℕ) (y : ℝ) : Prop :=
  ∃ (c : Fin (2 * r1 ^ 4 * i) → Fin nt → ℤ) (a : Fin (2 * r1 ^ 4 * i) → Fin nt → Fin X.r → Vsp X.dim),
    (∀ g t, |c g t| ≤ Nc) ∧ (∀ g t, TrOK X r1 (a g t)) ∧ y ≤ ∏ g, ∑ t, |(c g t : ℝ)| * thRat X s (a g t)
variable {X : PT E} {s : (Fin 1 → Vsp X.dim) → ℂ} {r1 i : ℕ} {y : ℝ}
variable {Y : PT E} {ψ : Vsp X.dim ≃ₗ[ℝ] Vsp Y.dim}
variable [IsCMField E] {r : ℕ} {Z : FD.Data E r} {x : FD.Frame Z.Ψ r}
end Torus
section Record
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (h : LawsP T) {j i : ℕ} (η : (recB h.toLawsCore).Cusp j (wEt D j i))
def nTerms (D : D7) : ℕ := 5 ^ (2 * PT.f D.host.E * D.R.r ^ 2)
def EtProdEps (N : ℝ) : Prop :=
  ∀ σ, GoodEmb T.Q.c σ → ∀ k, ∀ x ∈ ((T.U j σ).X k).dom,
    ∃ X : PT D.host.E, IsTorusAt ((T.U j σ).X k) x X ∧ (∃ w, EpsBy X w) ∧ ∃ s ∈ X.Sec 1 1, s ≠ 0 ∧
      ProdBound X s 5 N i (normAt T j σ (wEt D j i) η.1 k x)
end Record
end GlobalTheory.EtaProdCompare


