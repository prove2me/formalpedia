-- Prove2me | Definitions.hex_7d.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdPermThree
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdPermThree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:08:04.043004+00:00
-- url     : https://prove2.me/theorems/7d47730f-d8a5-512d-a149-e2a10ed0d34d
-- title:
--   Measure Preserving Prod Perm Three
-- statement:
--   Definitions and structural lemmas for Measure Preserving Prod Perm Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurePreservingProdPermThree.lean

import Definitions.hex_20.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UTransEMp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
section perms
variable {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ) [SFinite μa] [SFinite μb] [SFinite μc]
  [SFinite μd]
end perms
section phi
variable {k r : ℕ} (σ : Equiv.Perm (Fin r)) (y1 y1' : B.Mat k 0)
  (A : (C2.Lstidx σ.symm → ℂ) → Matrix (Fin r) (Fin r) ℂ) (hA : ∀ x, A x ∈ C2.UTset r)
  (hAc : ∀ i j, Measurable fun x => A x i j) (hAi : ∀ i j, Measurable fun x => (A x)⁻¹ i j)
def phiC (p : (C2.Lstidx σ.symm → ℂ) × U.Xi k r 0 0 σ) : (U.RC k r 0 × (G.UT r → ℂ)) × (U.RC k r 0 × (G.UT r → ℂ)) :=
  ((rnAct y1 p.2.1.1, StabilizerDisintegration.UC.fSp σ.symm (p.1, fun q => p.2.2.2.1 (StabilizerDisintegration.UC.iota σ q))),
   (rnAct y1' p.2.1.2, StabilizerDisintegration.utc ((A p.1)⁻¹ * G.upper p.2.2.2.2)))
instance : SFinite (U.muRC k r 0) := inferInstance
instance : SFinite (U.muXiH r 0 σ) := by unfold U.muXiH; infer_instance
def psiC (q : (U.RC k r 0 × (G.UT r → ℂ)) × (U.RC k r 0 × (G.UT r → ℂ))) :
    (C2.Lstidx σ.symm → ℂ) × U.Xi k r 0 0 σ :=
  (((StabilizerDisintegration.UC.eSp σ.symm).symm q.1.2).1,
    ((rnAct y1⁻¹ q.1.1, rnAct y1'⁻¹ q.2.1),
      (default, (fun l => ((StabilizerDisintegration.UC.eSp σ.symm).symm q.1.2).2 ((StabilizerDisintegration.UC.iota σ).symm l),
        StabilizerDisintegration.utc (A ((StabilizerDisintegration.UC.eSp σ.symm).symm q.1.2).1 * G.upper q.2.2)))))
end phi
end Formalism.FourierDecayAlt.P.PBM


