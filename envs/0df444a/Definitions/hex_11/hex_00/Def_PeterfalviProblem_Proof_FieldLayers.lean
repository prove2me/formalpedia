-- Prove2me | Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
-- name    : PeterfalviProblem_Proof_FieldLayers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:30:38.738796+00:00
-- url     : https://prove2.me/theorems/11000cb6-097a-4e3c-ac90-48e130b05170
-- title:
--   Field Layers
-- statement:
--   Definitions and structural lemmas for Field Layers, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
set_option autoImplicit false
namespace PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
def normOneVal (u : normOneUnits p q) : GaloisField p q :=
  ((u : (GaloisField p q)ˣ) : GaloisField p q)
noncomputable def unitElt (data : Witness p q G) (u : normOneUnits p q) : G :=
  data.sigma (SemidirectProduct.inr u)
noncomputable def layerFieldHom (data : Witness p q G) (i : ℕ) :
    Multiplicative (GaloisField p q) →* G :=
  (MulAut.conj (((conjGen data) ^ i)⁻¹) : G →* G).comp (fieldHom data)
end PeterfalviProblem


