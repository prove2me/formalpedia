-- Prove2me | Definitions.hex_d9.hex_78.Def_MLF_Covariance
-- name    : MLF_Covariance
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:05:50.079467+00:00
-- url     : https://prove2.me/theorems/d978cd85-7783-5301-b3c9-1e57b9f73cf9
-- title:
--   Covariance balance equation and the two-dimensional drift family
-- statement:
--   For finite real square matrices, the balance condition is defined by $AS+SA^{\mathsf T}+Q=0$. The two-dimensional family is $A_{a,\omega}=\begin{pmatrix}-a&-\omega\\\omega&-a\end{pmatrix}$. The definition itself does not require symmetry, positive definiteness, or existence of a stochastic process.
-- source:
--   追加定式化 MLF01。動機：An & Kang (2026), What we fit determines what we can explain, §4・§6, https://doi.org/10.3389/fnins.2026.2003835 。以下の有限行列の命題はこのミッションで追加した演習仕様であり、論文中の定理の転載ではありません。

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
namespace MindUploadLiterature.Covariance
def Balance {n : ℕ} (A S Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * S + S * A.transpose + Q = 0
def Rotation (a w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then -a else if i = 0 then -w else w
end MindUploadLiterature.Covariance


