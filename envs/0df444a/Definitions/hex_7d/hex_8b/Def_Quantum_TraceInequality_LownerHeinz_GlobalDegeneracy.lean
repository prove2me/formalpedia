-- Prove2me | Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
-- name    : Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:33:59.972633+00:00
-- url     : https://prove2.me/theorems/7d8bf071-92a1-56cc-a0ca-f43e9eae175f
-- title:
--   Global Degeneracy
-- statement:
--   Definitions and structural lemmas for Global Degeneracy, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/GlobalDegeneracy.lean

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit true
open CFC
namespace LownerHeinzCore
universe u
variable {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
local instance _p2m_local_instance_058c9a99cd_17 : ContinuousSMul ℝ ℂ := ⟨by
  have h : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  simpa only [Complex.real_smul] using h⟩
local instance _p2m_local_instance_058c9a99cd_21 : ContinuousSMul ℂ 𝓐 := by infer_instance
local instance _p2m_local_instance_058c9a99cd_22 : IsScalarTower ℝ ℂ 𝓐 := Real.isScalarTower (E := 𝓐) (A := ℂ)
end LownerHeinzCore
namespace LownerHeinzCore
universe u
open scoped ComplexOrder
end LownerHeinzCore
namespace LownerHeinzTheorem
universe u
end LownerHeinzTheorem


