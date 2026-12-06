-- Prove2me | Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:52.161573+00:00
-- url     : https://prove2.me/theorems/83cd6667-627a-5959-ba69-eb629f0bb9ed
-- title:
--   Is Transp Alt
-- statement:
--   Definitions and structural lemmas for Is Transp Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTranspAlt.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_a4.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__AutomorphicFormsFiniteUnitaryIff_abc7d3351fe22086
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThKAdm
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
structure IsTransp (B : Base F E) (W : Spc F E d) (L : Subgroup (UA σ W.J)) (I : Formalism.MainNotions.S.AutInst) (g : ℕ)
    (e : I.GA →* UA σ W.J) : Prop where
  surj : Function.Surjective e
  cont : Continuous e
  rat : ∀ γ ∈ I.GFset, e γ ∈ ratU σ W.J
  lev : ∀ k ∈ I.Kg g, e (1, k) ∈ L
  kinf : ∀ k : GlobalTheory.Dec.Kinf I, e (fun v => (k v : Formalism.REAL.UJ (I.ε v)), 1) ∈ KInf σ W B.emb
  real : ∀ x : I.Ginf, e (x, 1) ∈ UAt σ W (evI F)
  frame : ∃ (ι : InfinitePlace I.F ≃ InfinitePlace F) (Q : InfinitePlace I.F → Matrix (Fin d) (Fin I.n) ℂ)
    (Q' : InfinitePlace I.F → Matrix (Fin I.n) (Fin d) ℂ), (∀ v, Q' v * Q v = 1 ∧ Q v * Q' v = 1) ∧
    ∀ (x : I.Ginf) v, (mat (e (x, 1))).map (piInf (B.emb (ι v))) = Q v * Formalism.MainNotions.S.uMat (x v) * Q' v
end GlobalTheory.ThKAdm
end


