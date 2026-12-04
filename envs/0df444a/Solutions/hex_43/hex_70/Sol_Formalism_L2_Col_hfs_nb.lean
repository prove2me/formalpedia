-- Prove2me | solution 1 for Formalism.L2.Col.hfs_nb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:58.572795+00:00
-- url     : https://prove2.me/submissions/33195b7f-a436-48e6-91fc-f6f73ad9a30b

import Mathlib
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {X : Fields} {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L) {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (C : CoefPk X n (DecoSet X.E n ST SG)) (C' : CoefPk (X.coefExt L ι) n (DecoSet X.E n ST SG))
    (Λ : LevFam X.E X.K n SG) (Λ' : LevFam X.E L n SG) (P : Ideal (𝓞 X.E)) (i : ℕ) (d' : DecoSet X.E n ST SG) :
    ((formPts (X := X.coefExt L ι) C' Λ').nb P i d').map (Equiv.refl (DecoSet X.E n ST SG)).toEmbedding =
      (formPts C Λ).nb P i d' := by
  rw [show (Equiv.refl (DecoSet X.E n ST SG)).toEmbedding = Function.Embedding.refl _ from rfl,
    Finset.map_refl]
  rfl
end Formalism.L2.Col
