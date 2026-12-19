-- Prove2me | Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T07:56:25.065836+00:00
-- url     : https://prove2.me/theorems/d083cc09-351f-556c-b1fb-68099c809664
-- title:
--   Arithmetic checker interface: EndpointNormalizedValues541
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedValues541. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/EndpointNormalizedValues541.lean; Git blob 1874ca6899f860a93fecd261f6be85108600e59e; source SHA-256 42b6b9bb090b96b241449d2c8d59119712c7817ce95b122a34317e26421344ea; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaSchatten.AboveExponent.Checks

open ArithmeticGraph SourceTemplate

noncomputable def v0 (p tau mu : ℝ) : ℝ := p

noncomputable def v1 (p tau mu : ℝ) : ℝ := tau

noncomputable def v2 (p tau mu : ℝ) : ℝ := mu

noncomputable def v3 (p tau mu : ℝ) : ℝ := ((3 : ℚ) : ℝ)

noncomputable def v4 (p tau mu : ℝ) : ℝ := (v3 p tau mu)

noncomputable def v5 (p tau mu : ℝ) : ℝ := ((-1 : ℚ) : ℝ)

noncomputable def v6 (p tau mu : ℝ) : ℝ := (v5 p tau mu)

noncomputable def v7 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v8 (p tau mu : ℝ) : ℝ := (v7 p tau mu)

noncomputable def v9 (p tau mu : ℝ) : ℝ := (v8 p tau mu) / (v0 p tau mu)

noncomputable def v10 (p tau mu : ℝ) : ℝ := (v6 p tau mu) * (v9 p tau mu)

noncomputable def v11 (p tau mu : ℝ) : ℝ := (v4 p tau mu) ^ (v10 p tau mu)

noncomputable def v12 (p tau mu : ℝ) : ℝ := (v1 p tau mu) ^ (v0 p tau mu)

noncomputable def v13 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v14 (p tau mu : ℝ) : ℝ := (v13 p tau mu)

noncomputable def v15 (p tau mu : ℝ) : ℝ := (v14 p tau mu) + (v12 p tau mu)

noncomputable def v16 (p tau mu : ℝ) : ℝ := ((-1 : ℚ) : ℝ)

noncomputable def v17 (p tau mu : ℝ) : ℝ := (v16 p tau mu)

noncomputable def v18 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v19 (p tau mu : ℝ) : ℝ := (v18 p tau mu)

noncomputable def v20 (p tau mu : ℝ) : ℝ := (v19 p tau mu) / (v0 p tau mu)

noncomputable def v21 (p tau mu : ℝ) : ℝ := (v17 p tau mu) * (v20 p tau mu)

noncomputable def v22 (p tau mu : ℝ) : ℝ := (v15 p tau mu) ^ (v21 p tau mu)

noncomputable def v23 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v24 (p tau mu : ℝ) : ℝ := (v23 p tau mu)

noncomputable def v25 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)

noncomputable def v26 (p tau mu : ℝ) : ℝ := (v24 p tau mu) + (v25 p tau mu)

noncomputable def v27 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v28 (p tau mu : ℝ) : ℝ := (v27 p tau mu)

noncomputable def v29 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v30 (p tau mu : ℝ) : ℝ := (v29 p tau mu)

noncomputable def v31 (p tau mu : ℝ) : ℝ := (v30 p tau mu) / (v28 p tau mu)

noncomputable def v32 (p tau mu : ℝ) : ℝ := (v26 p tau mu) * (v31 p tau mu)

noncomputable def v33 (p tau mu : ℝ) : ℝ := (v32 p tau mu) ^ (v0 p tau mu)

noncomputable def v34 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v35 (p tau mu : ℝ) : ℝ := (v34 p tau mu)

noncomputable def v36 (p tau mu : ℝ) : ℝ := (v35 p tau mu) * (v33 p tau mu)

noncomputable def v37 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v38 (p tau mu : ℝ) : ℝ := (v37 p tau mu)

noncomputable def v39 (p tau mu : ℝ) : ℝ := (v38 p tau mu) + (v36 p tau mu)

noncomputable def v40 (p tau mu : ℝ) : ℝ := ((-1 : ℚ) : ℝ)

noncomputable def v41 (p tau mu : ℝ) : ℝ := (v40 p tau mu)

noncomputable def v42 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v43 (p tau mu : ℝ) : ℝ := (v42 p tau mu)

noncomputable def v44 (p tau mu : ℝ) : ℝ := (v43 p tau mu) / (v0 p tau mu)

noncomputable def v45 (p tau mu : ℝ) : ℝ := (v41 p tau mu) * (v44 p tau mu)

noncomputable def v46 (p tau mu : ℝ) : ℝ := (v39 p tau mu) ^ (v45 p tau mu)

noncomputable def v47 (p tau mu : ℝ) : ℝ := (v1 p tau mu) * (v22 p tau mu)

noncomputable def v48 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v49 (p tau mu : ℝ) : ℝ := (v48 p tau mu)

noncomputable def v50 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)

noncomputable def v51 (p tau mu : ℝ) : ℝ := (v49 p tau mu) + (v50 p tau mu)

noncomputable def v52 (p tau mu : ℝ) : ℝ := (v51 p tau mu) * (v22 p tau mu)

noncomputable def v53 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v54 (p tau mu : ℝ) : ℝ := (v53 p tau mu)

noncomputable def v55 (p tau mu : ℝ) : ℝ := (v54 p tau mu) / (v52 p tau mu)

noncomputable def v56 (p tau mu : ℝ) : ℝ := (v11 p tau mu) * (v55 p tau mu)

noncomputable def v57 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v58 (p tau mu : ℝ) : ℝ := (v57 p tau mu)

noncomputable def v59 (p tau mu : ℝ) : ℝ := (v58 p tau mu) * (v11 p tau mu)

noncomputable def v60 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v61 (p tau mu : ℝ) : ℝ := (v60 p tau mu)

noncomputable def v62 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)

noncomputable def v63 (p tau mu : ℝ) : ℝ := (v61 p tau mu) + (v62 p tau mu)

noncomputable def v64 (p tau mu : ℝ) : ℝ := (v63 p tau mu) * (v46 p tau mu)

noncomputable def v65 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v66 (p tau mu : ℝ) : ℝ := (v65 p tau mu)

noncomputable def v67 (p tau mu : ℝ) : ℝ := (v66 p tau mu) / (v64 p tau mu)

noncomputable def v68 (p tau mu : ℝ) : ℝ := (v59 p tau mu) * (v67 p tau mu)

noncomputable def v69 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v70 (p tau mu : ℝ) : ℝ := (v69 p tau mu)

noncomputable def v71 (p tau mu : ℝ) : ℝ := (v70 p tau mu) * (v32 p tau mu)

noncomputable def v72 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v73 (p tau mu : ℝ) : ℝ := (v72 p tau mu)

noncomputable def v74 (p tau mu : ℝ) : ℝ := (v73 p tau mu) + (v71 p tau mu)

noncomputable def v75 (p tau mu : ℝ) : ℝ := ((7/10 : ℚ) : ℝ)

noncomputable def v76 (p tau mu : ℝ) : ℝ := (v75 p tau mu)

noncomputable def v77 (p tau mu : ℝ) : ℝ := -(v76 p tau mu)

noncomputable def v78 (p tau mu : ℝ) : ℝ := (v1 p tau mu) + (v77 p tau mu)

noncomputable def v79 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v80 (p tau mu : ℝ) : ℝ := (v79 p tau mu)

noncomputable def v81 (p tau mu : ℝ) : ℝ := -(v1 p tau mu)

noncomputable def v82 (p tau mu : ℝ) : ℝ := (v80 p tau mu) + (v81 p tau mu)

noncomputable def v83 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v84 (p tau mu : ℝ) : ℝ := (v83 p tau mu)

noncomputable def v85 (p tau mu : ℝ) : ℝ := -(v46 p tau mu)

noncomputable def v86 (p tau mu : ℝ) : ℝ := (v84 p tau mu) + (v85 p tau mu)

noncomputable def v87 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v88 (p tau mu : ℝ) : ℝ := (v87 p tau mu)

noncomputable def v89 (p tau mu : ℝ) : ℝ := -(v11 p tau mu)

noncomputable def v90 (p tau mu : ℝ) : ℝ := (v88 p tau mu) + (v89 p tau mu)

noncomputable def v91 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v92 (p tau mu : ℝ) : ℝ := (v91 p tau mu)

noncomputable def v93 (p tau mu : ℝ) : ℝ := -(v22 p tau mu)

noncomputable def v94 (p tau mu : ℝ) : ℝ := (v92 p tau mu) + (v93 p tau mu)

noncomputable def v95 (p tau mu : ℝ) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v96 (p tau mu : ℝ) : ℝ := (v95 p tau mu)

noncomputable def v97 (p tau mu : ℝ) : ℝ := -(v47 p tau mu)

noncomputable def v98 (p tau mu : ℝ) : ℝ := (v96 p tau mu) + (v97 p tau mu)

noncomputable def v99 (p tau mu : ℝ) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v100 (p tau mu : ℝ) : ℝ := (v99 p tau mu)

noncomputable def v101 (p tau mu : ℝ) : ℝ := -(v2 p tau mu)

noncomputable def v102 (p tau mu : ℝ) : ℝ := (v100 p tau mu) + (v101 p tau mu)

noncomputable def interpretedModel (p tau mu : ℝ) : RealNormalizedRoots :=
  ⟨v11 p tau mu, v22 p tau mu, v32 p tau mu, v46 p tau mu, v47 p tau mu, v56 p tau mu, v68 p tau mu, v74 p tau mu, v1 p tau mu, v2 p tau mu, v102 p tau mu⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541


