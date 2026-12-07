-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm.carries_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:34.651479+00:00
-- url     : https://prove2.me/submissions/28afefbb-3c32-401d-90dc-f83f339dc1fa

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm
open GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm
theorem _root_.solution {g s : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {N : Submodule (𝓞 E) (Sp E n)}
    (hg : Formalism.L2.Herm.Carries g (Formalism.L2.Col.stdLat E n) N)
    (hgs : Formalism.L2.Herm.Carries (g * s) (Formalism.L2.Col.stdLat E n) N) :
    Formalism.L2.Herm.Carries s (Formalism.L2.Col.stdLat E n) (Formalism.L2.Col.stdLat E n) := fun x => by
  have h1 := hg ((g : Matrix (Fin n) (Fin n) _) *ᵥ x)
  have h2 := hgs ((g : Matrix (Fin n) (Fin n) _) *ᵥ x)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h1
  rw [h1] at h2
  rw [h2, _root_.mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul (g⁻¹), inv_mul_cancel,
    Units.val_one, Matrix.mul_one]
end GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm
