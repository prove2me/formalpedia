-- Prove2me | Definitions.hex_f3.hex_29.Def_OAI_Analysis_C0Absorption_Absorption
-- name    : OAI_Analysis_C0Absorption_Absorption
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T21:50:55.494451+00:00
-- url     : https://prove2.me/theorems/f329bc28-239c-467c-bd68-07906ba29c61
-- title:
--   The concrete absorption map and the embedding of c0
-- statement:
--   These notions belong to the construction of a separable Banach space $Z$ that contains no linear copy of $c_0$, yet $Z\times c_0$ is bi-Lipschitz equivalent to $Z$ and $Z$ is Lipschitz-universal for separable metric spaces. $Z$ is a completion of the space of molecules on the unit ball of $c_0$ (finitely supported functions with total sum zero), normed by test functions from carefully chosen Lipschitz classes. Let $Z$ be the concrete space, $Q:Z\to C_0(\mathrm{Labels})$ the correction operator, and $c_0\cong c_0\times C_0(\mathrm{Labels})$ the coordinate splitting.
--
--   1. **Lift and shift on pairs.** $\mathrm{absorptionK}(x,y)$ is the radial lift of the joined point in $c_0$. $\mathrm{absorptionG}(x,y)$ is the recomputed shift of the joined point.
--   2. **Absorption map.** For $z\in Z$ and $x\in c_0$,
--   $$
--   F(z,x)=z+\mathrm{absorptionK}\bigl(x,Qz\bigr),
--   $$
--   the triangular absorption map $Z\times c_0\to Z$.
--   3. **Embedding.** $x\mapsto F(0,x)$ is the bi-Lipschitz embedding of $c_0$ into $Z$.
--
--   These are the maps realizing $Z\times c_0\simeq_{\mathrm{Lip}}Z$ and $c_0\hookrightarrow_{\mathrm{Lip}}Z$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/C0Absorption/Absorption.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/C0Absorption/Absorption.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the C0Absorption mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_74.hex_54.Def_C0Absorption
import Definitions.hex_49.hex_bc.Def_OAI_Analysis_C0Absorption_Molecules
import Definitions.hex_ab.hex_b1.Def_OAI_Analysis_C0Absorption_Norm
import Definitions.hex_0d.hex_fd.Def_OAI_Analysis_C0Absorption_Completion
import Definitions.hex_33.hex_13.Def_OAI_Analysis_C0Absorption_Signs
import Definitions.hex_61.hex_56.Def_OAI_Analysis_C0Absorption_Lists
import Definitions.hex_47.hex_a2.Def_OAI_Analysis_C0Absorption_Pairings
import Definitions.hex_86.hex_6d.Def_OAI_Analysis_C0Absorption_Localization
import Definitions.hex_d3.hex_aa.Def_OAI_Analysis_C0Absorption_Coordinates
import Definitions.hex_df.hex_79.Def_OAI_Analysis_C0Absorption_Triangular
import Definitions.hex_64.hex_1f.Def_OAI_Analysis_C0Absorption_Tests
import Definitions.hex_64.hex_71.Def_OAI_Analysis_C0Absorption_Duality
import Definitions.hex_22.hex_51.Def_OAI_Analysis_C0Absorption_Selection
import Definitions.hex_78.hex_64.Def_OAI_Analysis_C0Absorption_Supports
import Definitions.hex_f0.hex_f4.Def_OAI_Analysis_C0Absorption_Operations
import Definitions.hex_72.hex_62.Def_OAI_Analysis_C0Absorption_Detection
import Definitions.hex_15.hex_db.Def_OAI_Analysis_C0Absorption_Grid
import Definitions.hex_62.hex_4a.Def_OAI_Analysis_C0Absorption_Weights
import Definitions.hex_b8.hex_4d.Def_OAI_Analysis_C0Absorption_Angles
import Definitions.hex_5b.hex_f9.Def_OAI_Analysis_C0Absorption_Blocks
import Definitions.hex_d7.hex_8c.Def_OAI_Analysis_C0Absorption_Correction
import Definitions.hex_21.hex_88.Def_OAI_Analysis_C0Absorption_Frozen
import Definitions.hex_e6.hex_0a.Def_OAI_Analysis_C0Absorption_Tags
import Definitions.hex_f0.hex_92.Def_OAI_Analysis_C0Absorption_Operators
import Definitions.hex_ab.hex_ab.Def_OAI_Analysis_C0Absorption_Shift
import Definitions.hex_49.hex_da.Def_OAI_Analysis_C0Absorption_Space
import Definitions.hex_b9.hex_2f.Def_OAI_Analysis_C0Absorption_Finite
import Definitions.hex_b1.hex_d3.Def_OAI_Analysis_C0Absorption_FiniteShift
import Definitions.hex_02.hex_48.Def_OAI_Analysis_C0Absorption_Onto

namespace OAI

open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
open NormedSpace

namespace C0Absorption
noncomputable section
open Set Filter Topology NormedSpace
open scoped NNReal BigOperators ZeroAtInfty

def absorptionK (x : C0 × BlockC0) : ConcreteSpace := concreteLift (inputCoordinates x)
def absorptionG (x : C0 × BlockC0) : BlockC0 := recomputedShift (inputCoordinates x)

def concreteAbsorption : ConcreteSpace × C0 → ConcreteSpace := absorptionMap correctionQ absorptionK

def concreteC0Embedding (x : C0) : ConcreteSpace := concreteAbsorption (0,x)

end
end C0Absorption

end OAI


