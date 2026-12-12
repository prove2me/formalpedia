-- Prove2me | Definitions.hex_d8.hex_8d.Def_MLF_Constraints
-- name    : MLF_Constraints
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:18:27.290212+00:00
-- url     : https://prove2.me/theorems/d88def87-555e-50d1-b8d7-4f07cc8d2600
-- title:
--   Weighted Gram matrix and the constrained linear system
-- statement:
--   From a real matrix $B\in\mathbb R^{e\times n}$ and weights $w$ we define $L=B^{\mathsf T}\operatorname{diag}(w)B$. For a constraint matrix $C\in\mathbb R^{m\times n}$, the action of the system is $(x,\lambda)\mapsto(Lx+C^{\mathsf T}\lambda,Cx)$. Here $B$ is a general real matrix; in the graph application, a difference matrix with edges as rows and nodes as columns is substituted.
-- source:
--   追加定式化 MLF03。動機：Sairanen (2026), From nodes to pathways, Theoryの式(3)・制約付きMNA、およびValidation and Limitations pp.934–935, https://doi.org/10.1162/NETN.a.589 。一般化した有限Gram行列と制約行列についての演習仕様であり、原著の実証結果の形式化ではありません。

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
namespace MindUploadLiterature.Constraints
def Lap {e n : ℕ} (B : Matrix (Fin e) (Fin n) ℝ) (w : Fin e → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B.transpose * Matrix.diagonal w * B
def System {e n m : ℕ} (B : Matrix (Fin e) (Fin n) ℝ) (w : Fin e → ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  ((Lap B w).mulVec z.1 + C.transpose.mulVec z.2, C.mulVec z.1)
end MindUploadLiterature.Constraints


