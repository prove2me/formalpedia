-- Prove2me | solution 1 for GlobalTheory.GLSlice.aeval_qdet_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:22:13.248674+00:00
-- url     : https://prove2.me/submissions/be08c4d1-8d66-4563-a9db-d824214814c5

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Theorems.hex_db.hex_43.Thm_GlobalTheory_GLSlice_rel_aeval_qdet
import Theorems.hex_4f.hex_95.Thm_GlobalTheory_GLSlice_Eop_slice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ} (f : Fin b ↪ Fin a)
namespace GlobalTheory.GLSlice
theorem _root_.solution (g : GA E a) (ψ : Sm E a) (τ : E →+* ℂ) (u : ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (Formalism.REAL.qdet (Eop (a := b) τ) u) P (slice f g ψ) =
      slice f g (Polynomial.aeval (Formalism.REAL.qdet (fun p q : Fin b => Eop (a := a) τ (f p) (f q)) u) P ψ) :=
  rel_aeval_qdet (LinearMap.graph (slice f g)) (fun p q => Eop τ (f p) (f q)) (Eop τ)
    (fun p q x hx => by
      have hx' : x.2 = slice f g x.1 := hx
      change Eop τ p q x.2 = _
      rw [hx', Eop_slice]) u P (ψ, slice f g ψ) rfl
end GlobalTheory.GLSlice
