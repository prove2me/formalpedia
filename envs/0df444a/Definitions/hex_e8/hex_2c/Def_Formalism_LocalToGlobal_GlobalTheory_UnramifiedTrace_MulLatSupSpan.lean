-- Prove2me | Definitions.hex_e8.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatSupSpan
-- name    : Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatSupSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T07:07:22.533634+00:00
-- url     : https://prove2.me/theorems/e82c7d02-b641-5423-96b2-5332e4ef6cd8
-- title:
--   Mul Lat Sup Span
-- statement:
--   Definitions and structural lemmas for Mul Lat Sup Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/MulLatSupSpan.lean

import Definitions.hex_1d.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TripMem
import Definitions.hex_f0.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_SameCommon
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
def IsCompMv (T : Forms0 D u) (v : (D.mem u).A.vT) (c c1 : (D.mem u).C.cls 0) (w : Fin (D.R.N 0) → D.host.E)
    (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c))
    (Γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (h : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (k : T.cls0.lev.U) : Prop :=
  (∀ v', v' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v') h.1 = 1) ∧
  bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) Γ.1 * (T.cls0.y c1).1 = (T.cls0.y c).1 * h.1 * k.1 ∧
  Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat Γ.1.1 (clsCrd D u 0 (Nat.zero_le _) c1)) =
    Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c) ∧
  Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (mulLat Γ.1.1 (Ld D u 0 (Nat.zero_le _) c1)) =
    Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c ⊔
      Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • w}) ∧
  ∀ (x : ↥(Ld D u 0 (Nat.zero_le _) c1))
    (hx : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (Γ.1.1 *ᵥ x.1) ∈ Lk T.atT 0 (Nat.zero_le _) v c),
    (D.fm u).fv 0 v c1 (T.lv0.pr v c1 x) = g (T.lv0.prk v c ⟨_, hx⟩)
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
end


