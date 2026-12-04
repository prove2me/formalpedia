-- Prove2me | Definitions.hex_40.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_ProjectionKernelEqFunctional
-- name    : Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_ProjectionKernelEqFunctional
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:53:50.728009+00:00
-- url     : https://prove2.me/theorems/40c0627d-abdb-5264-ab5b-2307c7d268c6
-- title:
--   Projection Kernel Eq Functional
-- statement:
--   Definitions and structural lemmas for Projection Kernel Eq Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/ProjectionKernelEqFunctional.lean

import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Definitions.hex_a2.hex_1b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatSmulInv
import Definitions.hex_46.hex_92.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaFun
import Definitions.hex_ec.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DualSigmaApply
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
def PtLatF (T : Forms0 D u) : Prop :=
  ∀ (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) (w1 w3 : Fin (D.R.N 0) → D.host.E) (s1 s3 : 𝓞 D.host.E)
    (hz1 : s1 • w1 ∈ Lk T.atT 0 (Nat.zero_le _) v c) (hz3 : s3 • w3 ∈ Lk T.atT 0 (Nat.zero_le _) v c),
    s1 ∉ T.atT.Pv v → s3 ∉ T.atT.Pv v → ∀ y : (D.fm u).lk 0 v c,
    T.lv0.prk v c ⟨_, hz1⟩ = T.atT.res v s1 • y → T.lv0.prk v c ⟨_, hz3⟩ = T.atT.res v s3 • y →
    Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c ⊔
              Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • w1}) ≤
      Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c ⊔
        Submodule.span (𝓞 D.host.E) {(((D.mem u).A.T : ℕ) : D.host.E)⁻¹ • w3})
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
end


